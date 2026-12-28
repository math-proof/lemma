/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/Section32.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Def.v1.Atlas.AlgebraicTopologyI.code.Section30.Part4
public import Theorem.Set.Atlas.v1.AlgebraicTopologyI.code.Section30
public import Mathlib.Topology.Basic
public import Mathlib.Topology.Sets.Closeds
public import Mathlib.Algebra.FiveLemma
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Def.v1.Atlas.AlgebraicTopologyI.code.Section32
public import Structure.OrientationTheorem.RelativeMVSequenceData.All_FunctionHrel_Union.All_Function_Hrel_Inter.All_FunctionHrelS.All_ExactMvδ_q_Mvα_q.All_ExactMvα_q_Mvβ_q.FunctionΓsec_ProdΓsecS.FunctionProdΓsecS_ΓsecInter.All_ImpEqS_0.ExactSecαSecβ.EqCompS.EqCompS
@[expose] public section
open Set Function


namespace OrientationTheorem

variable {M : Type*} [TopologicalSpace M]
/-- Abstract data witnessing that `G (⋂ j, A j)` is the colimit of the
sequence `G (A i)` along the inclusions `A (i+1) ⊆ A i`: restriction
maps `ρ i` to the intersection, transition maps `φ i j` compatible with
them, and the two filtered-colimit conditions (every element of the
limit comes from some `G (A i)`, and an element vanishing in the limit
already vanishes at some larger stage). -/
structure RelativeHomologyColimitData {X : Type*} [TopologicalSpace X]
    (A : ℕ → Set X)
    (G : Set X → Type*)
    [∀ K, AddCommGroup (G K)] where
  ρ : ∀ i, G (A i) →+ G (⋂ j, A j)
  φ : ∀ (i j : ℕ), i ≤ j → G (A i) →+ G (A j)
  compat : ∀ i j (hij : i ≤ j), (ρ j).comp (φ i j hij) = ρ i
  surj : ∀ (x : G (⋂ j, A j)), ∃ i, ∃ g : G (A i), ρ i g = x
  inj : ∀ i (g : G (A i)), ρ i g = 0 → ∃ j, ∃ hij : i ≤ j, φ i j hij g = 0

end OrientationTheorem
