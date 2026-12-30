module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.DifferentialAnalysis.code.HadamardDecomposition
open HadamardDecomposition
open scoped SchwartzMap
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[coordFun_eq_coordCLM](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialAnalysis/code/HadamardDecomposition.lean)
-/
@[path]
private lemma main
  {n : ℕ}
  {j : Fin n} :
-- imply
  coordFun n j = coordCLM n j := by
-- proof
  ext x; simp [coordFun, coordCLM, EuclideanSpace.proj]


/--
[coordFun_eq_coordCLM](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialAnalysis/code/HadamardDecomposition.lean)
-/
public abbrev HadamardDecomposition.coordFun_eq_coordCLM := @_root_.main



/--
[coordFun_hasTemperateGrowth](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialAnalysis/code/HadamardDecomposition.lean)
-/
@[path]
private lemma coordFun_hasTemperateGrowth_path
  {n : ℕ}
  {j : Fin n} :
-- imply
  Function.HasTemperateGrowth (coordFun n j) := by
-- proof
  rw [main]; exact ContinuousLinearMap.hasTemperateGrowth _


-- created on 2026-10-23
-- updated on 2026-12-30