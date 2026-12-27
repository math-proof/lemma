/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/HodgeTheoryMathlib.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Finsupp.Interval
public import Def.v1.Atlas.GeometryOfManifolds.code.HodgeTheoryMathlib.Part5
public import Structure.HodgeMathlib.IsElliptic.IsDifferentialOperator.All_ImpNe_0All_BijectivePrincipalSymbolDiffFormOrderCoeff
@[expose] public section


namespace HodgeMathlib

/-- A smoothing operator: gains one Sobolev derivative, $\|S\,x\|_{s+1} \le C\,\|x\|_s$. -/
structure IsSmoothingOp {n k : ℕ}
    (sobolevNorm : ℕ → DiffForm n (k + 1) → ℝ)
    (S : DiffForm n (k + 1) →ₗ[ℝ] DiffForm n (k + 1)) where
  regularity_improvement : ∀ (s : ℕ), ∃ (C : ℝ), C > 0 ∧
    ∀ (x : DiffForm n (k + 1)), sobolevNorm (s + 1) (S x) ≤ C * sobolevNorm s x

end HodgeMathlib
