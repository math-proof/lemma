/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.Algebra.Lie.Semisimple.Basic
public import Mathlib.Algebra.Lie.CartanSubalgebra
public import Mathlib.Algebra.Lie.Sl2
public import Mathlib.Algebra.Lie.Rank
public import Mathlib.Algebra.Lie.CartanExists
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.UniversalEnveloping
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.Basic
public import Mathlib.Topology.Irreducible
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Def.v1.Atlas.LieGroups.code.NilpotentCone.Part2
public import Structure.LieAlgebra.RootSystemData.Nat.Lt0RankVal.EqRankValRankComplex.FunctionFinRankVal.FunctionFinRankVal.FunctionFinRankVal.Type.All_EqU2045simpleRootVector_SimpleCorootVector.All_NeSimpleRootVector_0.All_NeSimpleCorootVector_0.EqFinrank_LieCentralizerComplex_HalfSumPosCorootsRank.All_ImpEqU2045halfSumPosCoroots.All_NotEvenFinrankComplex
public import Structure.LieAlgebra.IsPrincipalSl2Triple.IsSl2Triple.RootSystemData.Eq_Sum_SimpleRootVectorRootData.Eq_SMul2HalfSumPosCorootsRootData.IsNilpotentElementComplex
@[expose] public section
open scoped LieAlgebra
open Set


namespace LieAlgebra

variable (R : Type*) [CommRing R]
variable (L : Type*) [LieRing L] [LieAlgebra R L]
variable {R L}
variable [Module.Finite R L] [Module.Free R L]
section
variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
  [LieAlgebra.IsSemisimple ℂ 𝔤]
  [Module.Finite ℂ 𝔤] [Module.Free ℂ 𝔤]
structure BorelSubgroupData (𝔤 : Type*) [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
    [Module.Finite ℂ 𝔤] [Module.Free ℂ 𝔤]
    (rsd : RootSystemData 𝔤) where
  B : Type*
  instGroupB : Group B
  AdB : B → 𝔤 ≃ₗ⁅ℂ⁆ 𝔤
  AdB_mul : ∀ b₁ b₂ : B,
    (@AdB (@HMul.hMul B B B (@instHMul B instGroupB.toMul) b₁ b₂) : 𝔤 → 𝔤) =
    (AdB b₁ : 𝔤 → 𝔤) ∘ (AdB b₂ : 𝔤 → 𝔤)
  numPosRoots : ℕ
  rootVector : Fin numPosRoots → 𝔤
  isSimple : Fin numPosRoots → Prop
  instDecSimple : DecidablePred isSimple
  numSimple_eq_rank : (Finset.univ.filter (fun i => @decide (isSimple i) (instDecSimple i))).card
    = rsd.rankVal
  simpleRootVectorBij : Fin rsd.rankVal → Fin numPosRoots
  simpleRootVectorBij_isSimple : ∀ j, isSimple (simpleRootVectorBij j)
  simpleRootVectorBij_surj : ∀ i, isSimple i → ∃ j, simpleRootVectorBij j = i
  simpleRootVector_eq : ∀ j, rootVector (simpleRootVectorBij j) = rsd.simpleRootVector j
  H_torus : Type*
  instGroupH : Group H_torus
  embedH : @H_torus → B
  N_unip : Type*
  instGroupN : Group N_unip
  embedN : @N_unip → B
  torus_scaling : @H_torus → Fin numPosRoots → ℂˣ
  levi_decomp : ∀ (b : B),
    ∃ (t : @H_torus) (n : @N_unip),
      ∀ (x : 𝔤), (AdB b : 𝔤 → 𝔤) x =
        (AdB (@embedH t) : 𝔤 → 𝔤) ((AdB (@embedN n) : 𝔤 → 𝔤) x)
  unip_orbit_fwd : ∀ (n : @N_unip),
    ∃ (c : Fin numPosRoots → ℂ),
      (∀ i, isSimple i → c i = 1) ∧
      (@AdB (@embedN n) : 𝔤 → 𝔤)
          (∑ j : Fin rsd.rankVal, rootVector (simpleRootVectorBij j))
        = ∑ i, c i • rootVector i
  unip_orbit_bwd : ∀ (c : Fin numPosRoots → ℂ),
    (∀ i, isSimple i → c i = 1) →
    ∃ (n : @N_unip),
      (@AdB (@embedN n) : 𝔤 → 𝔤)
          (∑ j : Fin rsd.rankVal, rootVector (simpleRootVectorBij j))
        = ∑ i, c i • rootVector i
  torus_action_eq : ∀ (t : @H_torus) (i : Fin numPosRoots),
    (@AdB (@embedH t) : 𝔤 → 𝔤) (rootVector i) =
      (torus_scaling t i : ℂ) • rootVector i
  torus_simple_surj : ∀ (s : Fin rsd.rankVal → ℂˣ),
    ∃ (t : @H_torus), ∀ j, torus_scaling t (simpleRootVectorBij j) = s j
end

end LieAlgebra
