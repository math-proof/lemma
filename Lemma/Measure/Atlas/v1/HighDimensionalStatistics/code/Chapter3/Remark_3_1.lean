module
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.HighDimensionalStatistics.code.Chapter3.Remark_3_1
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open Chapter3


/--
[MSE_nonneg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter3/Remark_3_1.lean)
-/
@[path]
private lemma main
  {n : ℕ}
  {f_hat f : Fin n → ℝ} :
-- imply
  0 ≤ MSE f_hat f := by
-- proof
  unfold MSE
  apply mul_nonneg
  · apply div_nonneg zero_le_one (Nat.cast_nonneg n)
  · exact Finset.sum_nonneg fun i _ => sq_nonneg _

/--
[MSE_nonneg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter3/Remark_3_1.lean)
-/
public abbrev Chapter3.MSE_nonneg := @_root_.main


-- created on 2026-10-23
-- updated on 2026-12-29
