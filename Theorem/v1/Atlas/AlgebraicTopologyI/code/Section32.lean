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
public import Structure.OrientationTheorem.RelativeHomologyColimitData.All_Function.All_Function_Function.All_EqComp.All_Any_Eq.All_Imp_Any_Eq_0
public import Structure.OrientationTheorem.ColimitDataForDecreasingCompact.All_RelativeHomologyColimitData_Hrel.RelativeHomologyColimitData_Γsec.All_EqCompS.All_EqCompS
open Set Function


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/Section32.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace OrientationTheorem

variable {M : Type*} [TopologicalSpace M]

/-- Companion to `compact_decreasing_sequence_subset_open` rephrased in
complement form: if `K` is a compact subset of the complement of
`⋂ i, A i` where `A i` is a decreasing sequence of closed sets, then
`K ⊆ (A i)ᶜ` already for some `i`. Proved using the directed-cover
formulation of compactness. -/
lemma compact_subset_complement_eventually_aux
    {X : Type*} [TopologicalSpace X]
    (A : ℕ → Set X) (hA_closed : ∀ i, IsClosed (A i))
    (hA_decreasing : ∀ i, A (i + 1) ⊆ A i)
    (K : Set X) (hK : IsCompact K)
    (hKA : K ⊆ (⋂ i, A i)ᶜ) :
    ∃ i, K ⊆ (A i)ᶜ := by
  rw [compl_iInter] at hKA
  exact hK.elim_directed_cover _ (fun i => (hA_closed i).isOpen_compl) hKA
    (Monotone.directed_le (fun i j hij =>
      compl_subset_compl.mpr (antitone_nat_of_succ_le hA_decreasing hij)))

end OrientationTheorem
