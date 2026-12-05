import Theorem.Analysis.Calculus.HigherPartials
import Initialize.Tactic.Attr.Basic
open Real.Calculus.HigherPartials


/-- Mixed coordinate partial derivatives commute for a twice continuously differentiable real function. -/
@[path]
private lemma main
  {f : (Fin n → ℝ) → ℝ}
  {i j : Fin n}
  {x : Fin n → ℝ}
-- given
  (hf : ContDiff ℝ 2 f) :
-- imply
  partialDeriv (partialDeriv f i) j x = partialDeriv (partialDeriv f j) i x := by
-- proof
  rw [partialDeriv_partialDeriv_eq_fderiv_fderiv f i j x hf,
    partialDeriv_partialDeriv_eq_fderiv_fderiv f j i x hf]
  apply (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq


-- created on 2026-12-05
