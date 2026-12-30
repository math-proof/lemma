module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.Combinatorics.Enumerative.FallingKBinomialTransform
open scoped BigOperators
open MetaMathlibExt
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[binomialTransform_eq_sum](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/FallingKBinomialTransform.lean)
-/
@[path]
private lemma main
  {a : ℕ → ℤ}
  {n : ℕ} :
-- imply
  binomialTransform a n =
      ∑ i ∈ Finset.range (n + 1), (Nat.choose n i : ℤ) * a i := by
-- proof
  simp [binomialTransform, fallingKBinomialTransform, one_pow, mul_one]


-- created on 2026-10-20
-- updated on 2026-12-30