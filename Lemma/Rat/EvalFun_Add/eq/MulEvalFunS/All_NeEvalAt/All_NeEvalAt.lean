import Initialize.Tactic.Attr.Basic
import Def.AlgebraicCurve_PlaceEvaluation

open AlgebraicCurve

/--
[AlgebraicCurve_Divisor_evalFun_add](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_AlgebraicCurve_Divisor_evalFun_add.lean)
-/
@[path]
private lemma main
  [Field K] [Field F] [Algebra K F]
  {f : F}
  {D E : Divisor K F}
-- given
  (h₀ : ∀ v ∈ D.support, Place.evalAt v f ≠ 0)
  (h₁ : ∀ v ∈ E.support, Place.evalAt v f ≠ 0) :
-- imply
  Divisor.evalFun f (D + E) = Divisor.evalFun f D * Divisor.evalFun f E := by
-- proof
  classical
    refine Finsupp.prod_add_index (fun v _ => zpow_zero _) (fun v hv b₁ b₂ => ?_)
    refine zpow_add₀ ?_ b₁ b₂
    rcases Finset.mem_union.mp hv with h | h
    · exact h₀ v h
    · exact h₁ v h


-- created on 2026-10-23
-- updated on 2026-12-31
