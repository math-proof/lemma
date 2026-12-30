module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.Combinatorics.Enumerative.DombNumber
open scoped BigOperators
open MetaMathlibExt
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[dombNumber_unfold](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/DombNumber.lean)
-/
@[path]
private lemma main
  {n : ℕ} :
-- imply
  dombNumber n =
    ∑ k ∈ Finset.range (n + 1),
    n.choose k ^ 2 * (2 * k).choose k * (2 * (n - k)).choose (n - k) := by
-- proof
  unfold dombNumber dombTypeSum
  simp only [pow_one]


-- created on 2026-10-20
-- updated on 2026-12-30