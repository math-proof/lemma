module

public import Mathlib
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Def.v1.Atlas.GeometryOfManifolds.code.EllipticRegularityConcrete.Part3
public import Structure.EllipticRegularityConcrete.IsSmoothingOperator.All_Any_AndGt_0All_LeNorm_Add_1_Mul_NormSnorms.All_FunctionHasSobolevRegularitySnorms
public import Structure.EllipticRegularityConcrete.ConcreteParametrix.FunctionDiffFormS_Add_1.FunctionDiffFormS_Add_1.SobolevNorms.All_Eq_Add.IsSmoothingOperatorSobolevNorms

public section

open EllipticRegularityConcrete


namespace EllipticRegularityConcrete

/--
[isSmoothForm_sub](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/EllipticRegularityConcrete.lean)
-/
public theorem isSmoothForm_sub
  {n k : ℕ}
  {a b : DiffForm n k}
-- given
  (ha : IsSmoothForm a)
  (hb : IsSmoothForm b) :
-- imply
  IsSmoothForm (a - b) :=
-- proof
  ha.sub hb

end EllipticRegularityConcrete


-- created on 2026-10-23
