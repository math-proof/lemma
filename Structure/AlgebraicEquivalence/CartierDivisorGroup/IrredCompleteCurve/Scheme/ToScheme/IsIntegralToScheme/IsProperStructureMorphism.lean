/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/AlgebraicEquivalence.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.Topology.Connected.Basic
public import Def.v1.Atlas.AlgebraicGeometryI.code.AlgebraicEquivalence.Part3
@[expose] public section


namespace AlgebraicEquivalence.CartierDivisorGroup

universe u
open AlgebraicGeometry CategoryTheory Limits
/-- An *irreducible complete curve* over `S`: an integral scheme together with a proper structure
morphism to `S`. -/
structure IrredCompleteCurve (S : Scheme.{u}) where
  toScheme : Scheme.{u}
  structureMorphism : toScheme ⟶ S
  isIntegral : AlgebraicGeometry.IsIntegral toScheme
  isProper : IsProper structureMorphism

end AlgebraicEquivalence.CartierDivisorGroup
