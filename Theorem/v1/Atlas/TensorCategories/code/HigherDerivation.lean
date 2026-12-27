/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/HigherDerivation.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Lemma.Category.Atlas.v1.TensorCategories.code.HigherDerivation
set_option maxHeartbeats 800000

public section

universe v u w


namespace TensorCategories

section Ext1UnitVanishing

/-- Main vanishing theorem (used in the proof of Theorem 1.27.4): on a finite-dimensional
algebra in characteristic zero, the first higher derivation `χ 1` of any system is zero. -/
theorem higher_derivation_vanishes {k A : Type w} [Field k] [Ring A] [Algebra k A]
    {ε : A →ₐ[k] k} (hds : HigherDerivationSystem k A ε) [CharZero k] [FiniteDimensional k A] :
    hds.χ 1 = 0 :=
  higher_derivation_vanishes_eq hds

end Ext1UnitVanishing
end TensorCategories
