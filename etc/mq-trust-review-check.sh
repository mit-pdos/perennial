#!/usr/bin/env bash
# The merge queue's trust-review check (.github/workflows/merge-queue.yml, job
# `trust-review`): a pull request that touches the trusted base (tier 0 of
# .agents/skills/review-trusted/SKILL.md, `etc/trusted-delta.py --check`) must
# carry the review's verdict, committed by `etc/land.sh commit-review` as
# reviews/trusted/<branch>.md, for exactly its changes. The same conditions as
# `etc/land.sh mark-reviewed` and `push` check on the local verdict file:
#   - first non-blank line `Verdict: OK`;
#   - a `C<n>: PASS|NOTE|N/A` line for every criterion of CRITERIA.md (as on the
#     BASE side: a pull request cannot drop a criterion);
#   - a `Witness: needed|narrowing` line when the witness gate fires;
#   - `Patch-id:` equal to the patch-id of the pull request's changes against
#     the merge base (reviews/trusted/ excluded), so any edit after the review
#     invalidates it, and a merge of new lean commits does not.
# Who ran the review is not checked (as today: a convention, not enforced).
#
#   etc/mq-trust-review-check.sh BASE HEAD
set -u
base=${1:?BASE}; head=${2:?HEAD}
crit=.agents/skills/review-trusted/CRITERIA.md
mb=$(git merge-base "$base" "$head") || { echo "trust-review: no merge base of $base and $head"; exit 1; }
if delta=$(python3 etc/trusted-delta.py --check --no-diff "$mb..$head" 2>&1); then
  echo "trust-review: no change to the trusted base (tier 0): no review needed"; exit 0
fi
echo "trust-review: the change touches the trusted base (tier 0); looking for its committed verdict"
printf '%s\n' "$delta" | sed -n '/^### tier 0/,/^### tier 1/p' | grep '^- ' | head -20
pid=$(git diff "$mb" "$head" -- . ':(exclude)reviews/trusted/' | git patch-id --stable | cut -d' ' -f1)
gate_fires=0
python3 etc/trusted-delta.py --witness-gate "$mb..$head" | grep -q '^witness gate: no semantics addition' || gate_fires=1
ok=0
while read -r f; do
  v=$(git show "$head:$f" 2>/dev/null) || continue
  why=""
  printf '%s\n' "$v" | grep -qx "Patch-id: $pid" || why="its Patch-id is not $pid (the changes moved since the review)"
  [ -z "$why" ] && { printf '%s\n' "$v" | grep -m1 -v '^[[:space:]]*$' | grep -qE '^Verdict: OK\b' || why="its first line is not 'Verdict: OK'"; }
  if [ -z "$why" ]; then
    for n in $(git show "$base:$crit" | grep -oE '^[0-9]+\. \*\*' | grep -oE '^[0-9]+'); do
      printf '%s\n' "$v" | grep -qE "^C$n: (PASS|NOTE|N/A)\b" || { why="no passing C$n line"; break; }
    done
  fi
  [ -z "$why" ] && [ "$gate_fires" = 1 ] && { printf '%s\n' "$v" | grep -qE '^Witness: (needed|narrowing)\b' || why="the witness gate fires and it has no 'Witness:' line"; }
  if [ -z "$why" ]; then echo "trust-review: $f passes (Patch-id $pid)"; ok=1; break; fi
  echo "trust-review: $f does not count: $why"
done < <(git diff --name-only --diff-filter=AM "$mb" "$head" -- reviews/trusted/)
[ "$ok" = 1 ] && exit 0
echo "trust-review: FAILED: no committed verdict for these changes. Run /review-trusted --fix, then etc/land.sh commit-review, and push."
exit 1
