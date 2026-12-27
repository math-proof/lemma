module

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/HodgeTheoryMathlib.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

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
public import Structure.HodgeMathlib.HasParametrix.All_FunctionDiffFormS_Add_1.All_FunctionDiffFormS_Add_1.All_FunctionDiffFormS_Add_1.All_FunctionNatFunctionDiffForm_Add_1Real.All_Eq_Add.All_Eq_Add.All_IsSmoothingOpSobolevNorm.All_IsSmoothingOpSobolevNorm
public section

set_option autoImplicit false


namespace HodgeMathlib

/-- Typeclass providing a Sobolev regularity predicate $H^s$ on differential forms. -/
class HasSobolevSpaces (n : ℕ) where
  IsSobolevRegular : ℕ → ∀ {k : ℕ}, DiffForm n (k + 1) → Prop


end HodgeMathlib
