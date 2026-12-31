module
public import Mathlib
public import Structure.v1.Atlas.NumberTheoryI.code.RayClassFields


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/RayClassFields.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
noncomputable section

open scoped NumberField

namespace RayClassField

variable {K : Type*} [Field K] [NumberField K]

instance : CoeFun (Modulus K) (fun _ => Place K → ℕ) := ⟨Modulus.toFun⟩

end RayClassField
end
