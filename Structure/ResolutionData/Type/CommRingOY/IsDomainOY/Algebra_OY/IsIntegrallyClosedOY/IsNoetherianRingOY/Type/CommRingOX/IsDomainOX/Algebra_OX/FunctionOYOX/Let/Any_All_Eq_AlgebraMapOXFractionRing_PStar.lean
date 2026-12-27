/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/BorelWeil.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Algebra.Lie.Semisimple.Basic
public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.Algebra.Lie.Rank
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.Algebra.Lie.Weights.Killing
public import Mathlib.Algebra.Lie.Weights.RootSystem
public import Def.v1.Atlas.LieGroups.code.BorelWeil.Part5
@[expose] public section


universe u v
variable {k' : Type*} {𝔤' : Type*} [CommRing k'] [LieRing 𝔤'] [LieAlgebra k' 𝔤']
structure ResolutionData (k : Type*) [Field k] where
  OY : Type*
  [oyCommRing : CommRing OY]
  [oyIsDomain : IsDomain OY]
  [oyAlgebra : Algebra k OY]
  [oyIntegrallyClosed : IsIntegrallyClosed OY]
  [oyNoetherian : IsNoetherianRing OY]
  OX : Type*
  [oxCommRing : CommRing OX]
  [oxIsDomain : IsDomain OX]
  [oxAlgebra : Algebra k OX]
  pStar : OY →+* OX
  hProper : letI : Algebra OY OX := pStar.toAlgebra; Algebra.IsIntegral OY OX
  hFracIso : ∃ (φ : FractionRing OY ≃+* FractionRing OX),
    ∀ r : OY, φ (algebraMap OY (FractionRing OY) r) =
      algebraMap OX (FractionRing OX) (pStar r)
