module
public import Initialize.Tactic.Attr.Basic
public import Def.Combinatorics.FineNumber
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open MetaMathlibExt


/--
[fineNumber_eq_sum](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/FineNumber.lean)
-/
@[path]
private lemma main
  {n : ℕ} :
-- imply
  fineNumber n = 1 / ((n : ℚ) + 1) * ∑ i ∈ Finset.range (n + 1),
      (-2 : ℚ) ^ i * ((i : ℚ) + 1) * ((Nat.choose (2 * (n + 1)) (n - i) : ℕ) : ℚ) :=
-- proof
  rfl

/--
[fineNumber_eq_sum](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/FineNumber.lean)
-/
public abbrev MetaMathlibExt.fineNumber_eq_sum := @_root_.main


-- created on 2026-10-20
-- updated on 2026-12-29
