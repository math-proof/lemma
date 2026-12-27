/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/FractionalIdeals.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib
public import Instance.CommGroup.IdealClassGroup
public import Abbrev.Type.Type

@[expose] public section

open nonZeroDivisors


section IdealClassGroupDef

variable (A : Type*) [CommRing A] [IsDomain A]

noncomputable def IdealClassGroup.mk (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K] :
    (FractionalIdeal A⁰ K)ˣ →* IdealClassGroup A :=
  ClassGroup.mk K

end IdealClassGroupDef
