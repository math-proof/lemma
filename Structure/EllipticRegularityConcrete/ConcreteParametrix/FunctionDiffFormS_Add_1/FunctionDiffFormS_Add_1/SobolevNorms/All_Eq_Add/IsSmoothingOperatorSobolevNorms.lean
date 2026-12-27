/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/EllipticRegularityConcrete.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Def.v1.Atlas.GeometryOfManifolds.code.EllipticRegularityConcrete.Part3
public import Structure.EllipticRegularityConcrete.IsSmoothingOperator.All_Any_AndGt_0All_LeNorm_Add_1_Mul_NormSnorms.All_FunctionHasSobolevRegularitySnorms
@[expose] public section


namespace EllipticRegularityConcrete

/-- A concrete parametrix for an elliptic operator $L$: an approximate inverse $P$ with
$P \circ L = \mathrm{Id} + S$ for a smoothing remainder $S$. This is the key analytic input
for the elliptic regularity theorem $L\xi \in C^\infty \Rightarrow \xi \in C^\infty$. -/
structure ConcreteParametrix {n : ℕ} (k : ℕ)
    (L : DiffForm n (k + 1) → DiffForm n (k + 1)) where
  P : DiffForm n (k + 1) → DiffForm n (k + 1)
  S_left : DiffForm n (k + 1) → DiffForm n (k + 1)
  sobolevNorms : SobolevNorms n k
  PL_eq : ∀ (ξ : DiffForm n (k + 1)), P (L ξ) = ξ + S_left ξ
  S_left_smoothing : IsSmoothingOperator sobolevNorms S_left

end EllipticRegularityConcrete
