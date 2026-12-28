/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/Section25.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Def.v1.Atlas.AlgebraicTopologyI.code.Section25.Part4
public section


namespace KunnethTopological

/-- The topological Künneth sequence splits (non-naturally): a splitting of the short
exact sequence is given by the corresponding algebraic Künneth splitting transported
through the Eilenberg–Zilber isomorphism. -/
theorem kunnethShortExact_splitting
    (R : Type) [CommRing R] [IsPrincipalIdealRing R]
    (n : ℕ) (X Y : TopCat.{0}) :
    Nonempty (kunnethShortExact R n X Y).Splitting := by sorry

end KunnethTopological
