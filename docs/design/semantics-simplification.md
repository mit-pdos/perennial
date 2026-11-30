# Simplifying the semantics: proposals

Rules of the Go semantics (`Perennial/Golang/Defn`, `Perennial/GooseLang`) that look
removable, each a proposal for Upamanyu to accept or reject, not a change made. An entry
says what would go, why nothing is lost, and who uses it today. Once decided, an entry
records the decision and the commit that carried it out.

## Proposed

### The `_underlying` equations of `len`, `cap`, `delete` and `make3` (2026-11-30)

**Proposal.** Delete `PredeclaredSemantics.len_underlying`, `cap_underlying`,
`delete_underlying` and `make3_underlying` (`Golang/Defn/Predeclared.lean:1268-1271`, and their
`export`), each `functions b [t] = functions b [underlying t]` at every `t`.

**Why nothing is lost.** Every rule an equation leads to already applies at the named type
directly, through `[t ↓u …]`:

| builtin | rules, all at `[t ↓u …]` |
|---|---|
| `len` | `len_slice` (`Slice.lean:163`), `len_array` (`Array.lean:112`), `len_chan` (`Chan.lean:118`), `len_map` (`Map.lean:237`), `string_len_unfold` (`String.lean:52`) |
| `cap` | `cap_slice` (`Slice.lean:167`), `cap_array` (`Array.lean:116`), `cap_chan` (`Chan.lean:122`) |
| `delete` | `delete_map` (`Map.lean:214`) |
| `make3` | `make3_slice` (`Slice.lean:130`) |

So an equation only ever rewrites a call at a named type to the call at its underlying type,
where the same rule applies again. This completes the scheme of #719, which deleted the
`append`, `copy`, `clear`, `make1` and `make2` equations (`fc87579a1`): the rules of every
builtin then apply at the named type, and none relates a builtin at a named type to the one
at its underlying type. These four give no known contradiction today (their rules' closures
do not name the type, unlike `append_slice`'s), but each is a statement at every type that the
next rule to name its type in a closure would turn into a proof of `False`, as #719's did.
(The step-rule counterpart, `CoreSemantics.convert_underlying`, lifted a conversion to an
interface type, whose result names the type, from the underlying types to the named one; it
now takes `[NotInterface to_under]`, leaving those conversions to `convert_to_interface`:
#638 2b, `f5be43244`. These four equations are not step rules and that premise does not
apply to them.)

**Users.** None in Perennial (`git grep` at `fc87579a1`: only the declarations). In
etcd-grove, `delete_underlying` is rewritten with in six proofs
(`Proof/go_etcd_io/raft/v3/InvTracker.lean:881`, `Proof/k8s_io/apimachinery/pkg/util/sets/
DeleteNamed.lean:39`, and four of `Proof/go_etcd_io/etcd/server/v3/storage/mvcc/`) and in the
copies of `InvTracker.lean` in its parts; each rewrites `delete` at a named map type to
`wp_mapDelete`'s map type, which `wp_mapDelete_underlying` (`Golang/Theory/Map.lean:510`,
already at `[t ↓u go.MapType key_type elem_type]`) replaces. `len_underlying` appears there in
comments only; `cap_underlying` and `make3_underlying` not at all.

**Status.** Proposed, for Upamanyu; not done.
