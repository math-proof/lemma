module
public import Initialize.Tactic.Attr.Basic
public import Def.Combinatorics.Enumerative.RiordanNumber
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open scoped BigOperators
open MetaMathlibExt


/--
[riordanNumber_eq_sum](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/RiordanNumber.lean)
-/
@[path]
private lemma main
  {n : ℕ} :
-- imply
  riordanNumber n =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ (n - k) * ((n.choose k : ℤ) * (catalan k : ℤ)) :=
-- proof
  rfl

/--
[riordanNumber_eq_sum](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/RiordanNumber.lean)
-/
public abbrev MetaMathlibExt.riordanNumber_eq_sum := @_root_.main


-- created on 2026-10-20
-- updated on 2026-12-29
