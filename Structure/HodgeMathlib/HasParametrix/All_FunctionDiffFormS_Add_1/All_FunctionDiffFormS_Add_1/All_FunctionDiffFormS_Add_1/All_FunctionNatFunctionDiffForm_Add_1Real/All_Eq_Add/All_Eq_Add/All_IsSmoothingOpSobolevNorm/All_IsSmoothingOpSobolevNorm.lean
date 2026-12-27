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
public import Structure.HodgeMathlib.IsSmoothingOp.All_Any_AndGt_0All_LeSobolevNormAdd_1_Mul_SobolevNorm
@[expose] public section


namespace HodgeMathlib

/-- A parametrix for $L$: an operator $P$ with $PL = I + S_{\mathrm{left}}$ and $LP = I + S_{\mathrm{right}}$ modulo smoothing operators. -/
structure HasParametrix {n : ℕ}
    (L : ∀ {k : ℕ}, DiffForm n (k + 1) → DiffForm n (k + 1)) where
  P : ∀ {k : ℕ}, DiffForm n (k + 1) → DiffForm n (k + 1)
  S_left : ∀ {k : ℕ}, DiffForm n (k + 1) →ₗ[ℝ] DiffForm n (k + 1)
  S_right : ∀ {k : ℕ}, DiffForm n (k + 1) →ₗ[ℝ] DiffForm n (k + 1)
  sobolevNorm : ∀ {k : ℕ}, ℕ → DiffForm n (k + 1) → ℝ
  PL_eq : ∀ {k : ℕ} (α : DiffForm n (k + 1)), P (L α) = α + S_left α
  LP_eq : ∀ {k : ℕ} (α : DiffForm n (k + 1)), L (P α) = α + S_right α
  isSmoothing_S_left : ∀ {k : ℕ}, IsSmoothingOp (sobolevNorm (k := k)) (S_left (k := k))
  isSmoothing_S_right : ∀ {k : ℕ}, IsSmoothingOp (sobolevNorm (k := k)) (S_right (k := k))

end HodgeMathlib
