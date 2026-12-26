module
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.RingInvo
public import Def.v1.Atlas.EllipticCurves.code.TorsionEndomorphism.Part3
public import Theorem.Complex.Atlas.v1.EllipticCurves.code.TorsionEndomorphism
public import Def.v1.Atlas.EllipticCurves.code.EndAlgebra.Part2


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

/-- The endomorphism algebra of an elliptic curve `E`, defined as
`End(E) ⊗_ℤ ℚ`. This realises Definition 12.2 of Sutherland's *Elliptic Curves*:
`End^0(E) := End(E) ⊗_ℤ ℚ`. -/
noncomputable abbrev EndomorphismAlgebra : Type u :=
  (EndRing (E := E)) ⊗[ℤ] ℚ

end EndomorphismAlgebra
end WeierstrassCurve.Affine
