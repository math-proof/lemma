module
public import Initialize.Tactic.Attr.Basic
public import Notation.Algebra.Power


/--
[roth_pow_le_rpow_of_le_twice](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/RothAuxiliary.lean)
-/
@[path]
private lemma main
  {B q δ : ℝ}
  {S r : ℕ}
-- given
  (hB : 1 ≤ B)
  (hq : q ≥ 0)
  (hS : S ≤ 2 * r)
  (hbase : B² ≤ Real.rpow q δ) :
-- imply
  B ^ S ≤ Real.rpow q (δ * r) := by
-- proof
  calc
    _ ≤ B ^ (2 * r) := pow_le_pow_right₀ hB hS
    _ = B² ^ r := by rw [pow_mul]
    _ ≤ Real.rpow q δ ^ r := pow_le_pow_left₀ (by positivity) hbase r
    _ = Real.rpow (Real.rpow q δ) (r : ℝ) :=
      (Real.rpow_natCast _ _).symm
    _ = Real.rpow q (δ * (r : ℝ)) := (Real.rpow_mul hq _ _).symm


-- created on 2026-10-21
-- updated on 2026-12-07
