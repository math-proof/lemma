/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/AffineCoxeter/GeometricRealization.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Def.v1.Atlas.Buildings.code.AffineCoxeter.TitsCone.Part3
public import Theorem.v1.Atlas.Buildings.code.ChamberComplex.Basic
public import Def.v1.Atlas.Buildings.code.ChamberComplex.CoxeterComplex.Part2
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Basic
public import Def.v1.Atlas.Buildings.code.AffineCoxeter.GeometricRealization
@[expose] public section
open Finset BigOperators


/-- An abstract geometric realization of a Coxeter complex $(W, S)$: a topological space carrier
together with a $W$-indexed family of "chamber" subsets and a fundamental domain. -/
structure CoxeterComplexGeometricRealization (W : Type*) [Group W] (S : Set W) where
  carrier : Type*
  [topSpace : TopologicalSpace carrier]
  chamberMap : W → Set carrier
  fundamentalDomain : Set carrier

attribute [instance] CoxeterComplexGeometricRealization.topSpace
