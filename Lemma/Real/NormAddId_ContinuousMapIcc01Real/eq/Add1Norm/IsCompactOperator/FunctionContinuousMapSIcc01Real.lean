import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.NormedSpace.Daugavet


/--
[Daugavet](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/FunctionalAnalysis/Daugavet.lean)
-/
@[path]
private lemma main
  {T : ContinuousMap (Set.Icc (0 : ℝ) 1) ℝ →L[ℝ] ContinuousMap (Set.Icc (0 : ℝ) 1) ℝ}
-- given
  (h : IsCompactOperator T) :
-- imply
  ‖ContinuousLinearMap.id ℝ (ContinuousMap (Set.Icc (0 : ℝ) 1) ℝ) + T‖ = 1 + ‖T‖ := by
-- proof
  apply FunctionalAnalysis.DaugavetWanted.daugavet T h


-- created on 2026-10-10
-- updated on 2026-12-17
