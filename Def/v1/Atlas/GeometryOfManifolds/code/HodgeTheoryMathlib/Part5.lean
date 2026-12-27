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
public import Def.v1.Atlas.GeometryOfManifolds.code.HodgeTheoryMathlib.Part4
public import Structure.HodgeMathlib.IsDifferentialOperator.Nat.All_FunctionMultiIndex_FunctionDiffFormS_Add_1.All_ImpGtMultiIndexDegree_OrderAll_EqCoeff.All_FunctionMultiIndex_FunctionDiffFormS_Add_1.All_Eq_Sum_Coeff_PartialDeriv.All_Eq_Add.All_Eq_SMul

@[expose] public section

set_option autoImplicit false


namespace HodgeMathlib

/-- The principal symbol $\sigma(L)(\xi)$ of a differential operator $L$, extracted from its top-order coefficients. -/
noncomputable def IsDifferentialOperator.symbol {n : ℕ}
    {L : ∀ {k : ℕ}, DiffForm n (k + 1) → DiffForm n (k + 1)}
    (hL : IsDifferentialOperator (n := n) L) (ξ : Fin n → ℝ) {k : ℕ} :
    DiffForm n (k + 1) → DiffForm n (k + 1) :=
  principalSymbolDiffForm hL.order hL.coeff ξ

end HodgeMathlib
