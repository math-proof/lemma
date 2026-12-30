module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Def.v1.Atlas.GeometryOfManifolds.code.EllipticRegularityConcrete.Part3
public import Structure.EllipticRegularityConcrete.IsSmoothingOperator.All_Any_AndGt_0All_LeNorm_Add_1_Mul_NormSnorms.All_FunctionHasSobolevRegularitySnorms
public import Structure.EllipticRegularityConcrete.ConcreteParametrix.FunctionDiffFormS_Add_1.FunctionDiffFormS_Add_1.SobolevNorms.All_Eq_Add.IsSmoothingOperatorSobolevNorms
open EllipticRegularityConcrete
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[isSmoothForm_sub](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/EllipticRegularityConcrete.lean)
-/
@[path]
private lemma main
  {n k : ℕ}
  {a b : DiffForm n k}
-- given
  (ha : IsSmoothForm a)
  (hb : IsSmoothForm b) :
-- imply
  IsSmoothForm (a - b) :=
-- proof
  ha.sub hb


-- created on 2026-10-23
-- updated on 2026-12-30