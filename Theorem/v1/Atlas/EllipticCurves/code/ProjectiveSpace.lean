/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ProjectiveSpace.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Def.v1.Atlas.EllipticCurves.code.ProjectiveSpace
public import Abbrev.ProjectiveSpace.Type.Type
open scoped LinearAlgebra.Projectivization

public section

noncomputable section

namespace ProjectiveSpace

variable (n : ℕ) (k : Type*) [Field k]

example : Nonempty (Plane k) := inferInstance


example : Nonempty (Line k) := inferInstance

end ProjectiveSpace
end
