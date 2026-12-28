module
public import Inductive.v1.Atlas.EllipticCurves.code.EndAlgClassification
public import Theorem.Complex.Atlas.v1.EllipticCurves.code.EndAlgClassification
public import Def.v1.Atlas.EllipticCurves.code.EndomorphismNorm
public import Instance.Nontrivial.End0
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.RingInvo
public import Def.v1.Atlas.EllipticCurves.code.TorsionEndomorphism.Part3
public import Theorem.Complex.Atlas.v1.EllipticCurves.code.TorsionEndomorphism
public import Abbrev.v1.Atlas.EllipticCurves.code.EndAlgebra
public import Instance.Ring.EndomorphismAlgebra
public import Instance.Algebra.Rat.EndomorphismAlgebra
open scoped TensorProduct


@[expose] public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/EndomorphismNorm.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace PositiveDefiniteInvolutionAlgebra

variable {F : Type*} [Field F] [DecidableEq F]

/-- The reduced trace `T : End⁰(E) → ℚ` of an endomorphism, obtained from the
PD-involution structure on `End⁰(E)`. -/
noncomputable def End0.T (E : WeierstrassCurve.Affine F) (α : End0 E) : ℚ :=
  @PositiveDefiniteInvolutionAlgebra.traceMap (End0 E)
    (WeierstrassCurve.Affine.EndomorphismAlgebra.instRing E)
    (WeierstrassCurve.Affine.EndomorphismAlgebra.instAlgebra E)
    (WeierstrassCurve.Affine.EndomorphismAlgebra.instPDInvAlgebra E) α

/-- The characteristic polynomial of an endomorphism `α`, as the polynomial
`X² - T(α) X + N(α) ∈ ℚ[X]`. -/
noncomputable def End0.charPolyOf (E : WeierstrassCurve.Affine F) (α : End0 E) : Polynomial ℚ :=
  Polynomial.X ^ 2 - Polynomial.C (End0.T E α) * Polynomial.X + Polynomial.C (End0.N E α)

end PositiveDefiniteInvolutionAlgebra
