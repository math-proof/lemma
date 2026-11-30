module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.DifferentialAnalysis.code.SobolevDuality
open Real MeasureTheory MeasureTheory.Measure TestFunctions SobolevDuality
open scoped FourierTransform ComplexInnerProductSpace SchwartzMap
public section


/--
[sobolevWeight_pos](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialAnalysis/code/SobolevDuality.lean)
-/
@[path]
private lemma main
  {n : ℕ}
  {s : ℝ}
  {ξ : EuclideanSpace ℝ (Fin n)} :
-- imply
  sobolevWeight n s ξ > 0 :=
-- proof
  Real.rpow_pos_of_pos (japaneseBracket_pos n ξ) s


-- created on 2026-10-23
-- updated on 2026-11-30
