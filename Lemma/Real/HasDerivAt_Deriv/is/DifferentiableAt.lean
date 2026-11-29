import Mathlib.Analysis.Calculus.Deriv.Basic
import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Real.HasDerivAt_Deriv.is.DifferentiableAt)
- [comm](?lemma=Real.HasDerivAt_Deriv.is.DifferentiableAt)
- [mp](?lemma=Real.HasDerivAt_Deriv.is.DifferentiableAt)
- [mpr](?lemma=Real.HasDerivAt_Deriv.is.DifferentiableAt)
-/
@[path, comm, mp, mpr]
private lemma main
  {f : ℝ → ℝ}
  {x : ℝ} :
-- imply
  HasDerivAt f (deriv f x) x ↔ DifferentiableAt ℝ f x := by
-- proof
  apply Iff.intro
  · apply HasDerivAt.differentiableAt
  · apply DifferentiableAt.hasDerivAt


-- created on 2026-11-05
