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
public import Structure.AlgebraicEquivalence.CartierDivisorGroup.IrredCompleteCurve.Scheme.ToScheme.IsIntegralToScheme.IsProperStructureMorphism
@[expose] public section


namespace AlgebraicEquivalence.CartierDivisorGroup

universe u
open AlgebraicGeometry CategoryTheory Limits
/-- A morphism of `S`-curves: a scheme morphism over `S`. -/
structure CurveMorphism {S : Scheme.{u}}
    (X Y : IrredCompleteCurve S) where
  morphism : X.toScheme ⟶ Y.toScheme
  compatible : morphism ≫ Y.structureMorphism = X.structureMorphism

end AlgebraicEquivalence.CartierDivisorGroup
