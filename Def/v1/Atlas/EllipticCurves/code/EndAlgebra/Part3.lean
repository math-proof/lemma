module
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.RingInvo
public import Def.v1.Atlas.EllipticCurves.code.TorsionEndomorphism.Part3
public import Theorem.Complex.Atlas.v1.EllipticCurves.code.TorsionEndomorphism
public import Abbrev.v1.Atlas.EllipticCurves.code.EndAlgebra
public import Instance.Ring.EndomorphismAlgebra
public import Instance.Algebra.Rat.EndomorphismAlgebra


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/EndAlgebra.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
universe u

open scoped TensorProduct


namespace WeierstrassCurve.Affine

variable {F : Type u} [Field F] [DecidableEq F]

section EndomorphismAlgebra

variable (E : WeierstrassCurve.Affine F)

/-- The canonical ring homomorphism `End(E) → End(E) ⊗_ℤ ℚ` sending an endomorphism
`α` to `α ⊗ 1`. -/
noncomputable def EndomorphismAlgebra.ofEndRing :
    (EndRing (E := E)) →+* (EndomorphismAlgebra E) :=
  Algebra.TensorProduct.includeLeftRingHom

end EndomorphismAlgebra
end WeierstrassCurve.Affine
