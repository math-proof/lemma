/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/EndomorphismNorm.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Inductive.v1.Atlas.EllipticCurves.code.EndAlgClassification
public import Theorem.Complex.Atlas.v1.EllipticCurves.code.EndAlgClassification
public import Abbrev.v1.Atlas.EllipticCurves.code.EndomorphismNorm
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.RingInvo
public import Def.v1.Atlas.EllipticCurves.code.TorsionEndomorphism.Part3
public import Theorem.Complex.Atlas.v1.EllipticCurves.code.TorsionEndomorphism
public import Abbrev.v1.Atlas.EllipticCurves.code.EndAlgebra
public import Instance.Ring.EndomorphismAlgebra
public import Instance.Algebra.Rat.EndomorphismAlgebra

@[expose] public section

open scoped TensorProduct


namespace WeierstrassCurve.Affine.EndomorphismAlgebra

/-- The Rosati positive-definite involution algebra structure on `End⁰(E)`. -/
noncomputable def instPDInvAlgebra {F : Type*} [Field F] [DecidableEq F]
    (E : WeierstrassCurve.Affine F) :
    PositiveDefiniteInvolutionAlgebra (PositiveDefiniteInvolutionAlgebra.End0 E) := by
  -- upstream gap: the Rosati involution and positive-definite reduced norm on
  -- `End⁰(E)` are not yet constructed in Def/Instance scope.
  sorry

end WeierstrassCurve.Affine.EndomorphismAlgebra

namespace PositiveDefiniteInvolutionAlgebra

variable {F : Type*} [Field F] [DecidableEq F]

/-- The Rosati dual / canonical involution of an element of `End⁰(E)`,
obtained from the PD-involution algebra structure on the endomorphism algebra. -/
noncomputable def End0.dual (E : WeierstrassCurve.Affine F) (α : End0 E) : End0 E :=
  @PositiveDefiniteInvolutionAlgebra.invol (End0 E)
    (WeierstrassCurve.Affine.EndomorphismAlgebra.instRing E)
    (WeierstrassCurve.Affine.EndomorphismAlgebra.instAlgebra E)
    (WeierstrassCurve.Affine.EndomorphismAlgebra.instPDInvAlgebra E) α

/-- The reduced norm `N : End⁰(E) → ℚ` of an endomorphism, obtained from the
PD-involution algebra structure on `End⁰(E)`. Geometrically this is the
degree of an isogeny (extended ℚ-linearly). -/
noncomputable def End0.N (E : WeierstrassCurve.Affine F) (α : End0 E) : ℚ :=
  @PositiveDefiniteInvolutionAlgebra.normMap (End0 E)
    (WeierstrassCurve.Affine.EndomorphismAlgebra.instRing E)
    (WeierstrassCurve.Affine.EndomorphismAlgebra.instAlgebra E)
    (WeierstrassCurve.Affine.EndomorphismAlgebra.instPDInvAlgebra E) α

end PositiveDefiniteInvolutionAlgebra
