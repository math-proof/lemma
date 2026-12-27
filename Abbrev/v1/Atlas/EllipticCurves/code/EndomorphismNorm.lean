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
public import Instance.v1.Atlas.EllipticCurves.code.EndomorphismNorm
public import Abbrev.v1.Atlas.EllipticCurves.code.EndAlgebra
@[expose] public section

open scoped TensorProduct


namespace PositiveDefiniteInvolutionAlgebra

universe u

variable {F : Type u} [Field F] [DecidableEq F] (E : WeierstrassCurve.Affine F)

/-- The rational endomorphism algebra `End⁰(E) = End(E) ⊗_ℤ ℚ` of an elliptic
curve `E`, an abbreviation for `EndomorphismAlgebra E`. -/
noncomputable abbrev End0 := WeierstrassCurve.Affine.EndomorphismAlgebra E

end PositiveDefiniteInvolutionAlgebra
