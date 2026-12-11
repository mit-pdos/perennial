# The merge queue's runner on the build VM (draft, for the pilot)

`.github/workflows/merge-queue.yml`'s job `verify` runs on a self-hosted runner with the labels
`self-hosted, perennial-vm`, on the build VM (192 cores, 731 GB). This file is what an admin does once
to set it up. Design and reasons: etcd-grove `notes/land-queue-redesign.md`.

What the runner must be:

- **Its own Unix user** (`ghrunner`), with no sudo, no ssh keys or GitHub tokens of anyone, no write
  access to other users' homes (`upamanyus`'s `~/work`, the VM-wide `/shared/*` of the existing land
  queue). The only credential it holds is the runner's own registration, and each job's short-lived
  `GITHUB_TOKEN` (the workflow asks for `contents: read` only).
- **Persistent**, not ephemeral: its workspace (`_work/perennial/perennial`) keeps `.lake/` between jobs,
  so each merge group builds incrementally (Perennial cold: about 5 minutes on the VM; a typical change:
  under 1).
- **Visible**: a systemd service, listed in GitHub's runner list. To stop it, remove it in
  Settings, Actions, Runners, or `sudo systemctl stop` it. Its code is the workflow file of the commit it
  checks, so a change to the check reaches every run at once.

## Who does what

| step | who | needs |
|---|---|---|
| 1-3 (user, runner install, service) | the VM's owner (zeldovich) | root on the VM |
| registration token | a Perennial admin (Upamanyu or Frans) | admin on mit-pdos/perennial |
| runner group (only for an org-level runner) | an mit-pdos org owner | org admin |
| 5 (the VM stays up during jobs) | the VM's owner | root on the VM |

## 1. The user and its disk

```bash
sudo useradd --create-home --home-dir /mnt/rocq/ghrunner --shell /bin/bash ghrunner
sudo chmod 700 /mnt/rocq/ghrunner
# no sudo, no extra groups
id ghrunner            # uid=... gid=... groups=ghrunner (only)
# it must not write to the existing land queue's or other users' directories:
sudo -u ghrunner test -w /shared && echo "FIX: ghrunner can write /shared"
sudo -u ghrunner test -r /mnt/rocq/upamanyus/work && echo "FIX: ghrunner can read upamanyus's work dir"
```

`/mnt/rocq` is the VM's big shared disk. The runner's home is on it, under a quota of its own
(step 4).

## 2. Install the runner

The runner version and checksum come from the "New self-hosted runner" page (Settings, Actions,
Runners, New self-hosted runner, Linux x64). Copy them from there rather than from here.

```bash
sudo -iu ghrunner
mkdir -p ~/actions-runner && cd ~/actions-runner
V=<version from the page>      # e.g. 2.3xx.x
curl -fsSLo runner.tgz https://github.com/actions/runner/releases/download/v$V/actions-runner-linux-x64-$V.tar.gz
echo "<sha256 from the page>  runner.tgz" | sha256sum -c
tar xzf runner.tgz
```

**Registration token.** A Perennial admin, in Settings, Actions, Runners, New self-hosted runner, copies
the `--token` value. Or from a shell with an admin token:
`gh api -X POST repos/mit-pdos/perennial/actions/runners/registration-token --jq .token`.
The token expires in an hour and only registers.

```bash
./config.sh --unattended \
  --url https://github.com/mit-pdos/perennial \
  --token <registration token> \
  --name vm-perennial-1 \
  --labels perennial-vm \
  --work _work
```

This is a repository-level runner, which only Perennial's jobs can use. For etcd-grove, later, register
a second runner (`--url https://github.com/mit-pdos/etcd-grove --labels etcd-grove-vm --name
vm-etcd-grove-1`) in its own directory (`~/actions-runner-etcd-grove`), so that each repository has its
own warm workspace and a stuck job of one does not block the other. An org-level runner group limited to
the two repositories also works, but needs an org owner.

Environment for every job, in the runner's `.env` file, which the runner reads at start:

```bash
cat >> ~/actions-runner/.env <<'EOF'
LEAN_NUM_THREADS=48
EOF
```

`LEAN_NUM_THREADS` sizes Lake's job pool as in `vmlake` (40 by default there). 48 leaves most of the VM to
the other builds.

## 3. Run it as a service

```bash
exit                                    # back to the admin user
cd /mnt/rocq/ghrunner/actions-runner
sudo ./svc.sh install ghrunner          # a systemd unit actions.runner.mit-pdos-perennial.vm-perennial-1
sudo systemctl edit actions.runner.mit-pdos-perennial.vm-perennial-1.service
```

with this drop-in, which caps what one job can take:

```ini
[Service]
MemoryMax=192G
TasksMax=8192
Nice=5
```

```bash
sudo ./svc.sh start
sudo ./svc.sh status
```

The runner shows as Idle in Settings, Actions, Runners.

## 4. Disk

- The job's first step refuses to build below 40 GB free (`MQ_MIN_FREE_GB`), with a message saying it is
  infrastructure, not the change.
- The runner's own use is one Perennial workspace (about 2 GB with `.lake`), Lake's artifact cache in
  `~/.cache` and Go's build cache. For etcd-grove, a workspace is about 17 GB plus `.lake/build`
  (about 45 GB measured on the existing VM mirrors).
- Daily trim, as `ghrunner` (`crontab -e`):

  ```
  17 4 * * * find ~/.cache/lake -type f -atime +7 -delete; go clean -cache -testcache 2>/dev/null; true
  ```

  Never delete `_work/*/*/.lake` itself: the next job would rebuild from nothing (5 minutes for
  Perennial, hours for etcd-grove).

## 5. Keep the VM up while a job runs

The VM powers itself off after 30 idle minutes (`/usr/local/sbin/rocq-idle-check`), and it counts only
live ssh sessions as busy, not `lean` or `lake` processes. A runner job has no ssh session, so the VM
could stop in the middle of one. The VM's owner should make the idle check also treat a running job
as busy, e.g.

```bash
pgrep -u ghrunner -f Runner.Worker >/dev/null && exit 0   # a job is running: busy
```

An idle runner keeps no ssh session open, so the VM still powers off when the queue is empty. While
the VM is off, the runner is offline: merge-group jobs wait (GitHub keeps a self-hosted job queued for
up to 24 hours), and the queue's status-check timeout (step 6 of the design's settings) removes the
pull request when that runs out first. Someone has to start the VM, as today.

## 6. Check it

From the Actions tab, run `merge-queue` with "Run workflow" (`workflow_dispatch`) on a branch, with
`base` set to `origin/lean`'s commit. The `verify` job should run on `vm-perennial-1` and pass. A second
run should take a minute or two (warm workspace).

## Removing it

```bash
sudo ./svc.sh stop && sudo ./svc.sh uninstall
sudo -iu ghrunner bash -c 'cd ~/actions-runner && ./config.sh remove --token <removal token>'
```

The removal token is on the runner's page in Settings, Actions, Runners. Removing the runner there
also stops GitHub sending it jobs.
