module
import all Def.StatisticalMechanics.Code.Sharpness.Claim1IsingComplete.Part2
import all Def.StatisticalMechanics.Code.Sharpness.ClaimIsingFull
import all Def.StatisticalMechanics.Code.Sharpness.ClaimIsingFull.Part4
import all Def.StatisticalMechanics.Code.Sharpness.CurrentRep
import all Def.StatisticalMechanics.Code.Sharpness.CurrentRep.Part4
import all Def.StatisticalMechanics.Code.Sharpness.DeltaBound
import all Def.StatisticalMechanics.Code.Sharpness.FluxEdgeCopyBridge.Part3
public import Mathlib
public import Theorem.StatisticalMechanics.Code.Sharpness.Claim1IsingComplete.Part4
public import Theorem.StatisticalMechanics.Code.Sharpness.SwitchingDichotomy.Part2
public import Theorem.StatisticalMechanics.Code.Ising.TwoReplica.Part7
public import Def.StatisticalMechanics.Code.Sharpness.DeltaBound
open SimpleGraph Finset
open scoped BigOperators symmDiff
open Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 8000000


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Sharpness/DeltaBound.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech

namespace Sharpness

open FluxEdgeCopy

variable {V : Type*} [Fintype V] [DecidableEq V]

variable (G : SimpleGraph V) [DecidableRel G.Adj]


theorem sourcePairDisconn_eq_deltaPair_add (β : ℝ) (J : Sym2 V → ℝ)
    {o x y g : V}
    (hox : o ≠ x) (hoy : o ≠ y) (hog : o ≠ g)
    (hxy : x ≠ y) (hxg : x ≠ g) (hyg : y ≠ g) :
    sourcePairDisconnSum G β J {o, x, y, g} ∅ o g =
      isingDeltaPairSum G β J o x y g +
        isingDeltaPairSum G β J o y x g := by
  let P₁ : Current V → Prop := fun m =>
    CurrentConnected G m o x ∧ CurrentConnected G m y g ∧
      ¬ CurrentConnected G m o g
  let P₂ : Current V → Prop := fun m =>
    CurrentConnected G m o y ∧ CurrentConnected G m x g ∧
      ¬ CurrentConnected G m o g
  have hs₁ := summable_gatedSourcePairSummand G β J {o, x, y, g} ∅ P₁
  have hs₂ := summable_gatedSourcePairSummand G β J {o, x, y, g} ∅ P₂
  unfold sourcePairDisconnSum isingDeltaPairSum gatedSourcePairSum
  rw [deltaSource_eq_four hox hoy hog hxy hxg hyg]
  rw [deltaSource_eq_four hoy hox hog hxy.symm hyg hxg]
  rw [show ({o, y, x, g} : Finset V) = {o, x, y, g} by
    ext z; simp [or_comm, or_left_comm]]
  rw [← hs₁.tsum_add hs₂]
  apply tsum_congr
  rintro ⟨p, q⟩
  let m := ofEdgeFun G (fun e => p e + q e)
  by_cases hp : sources G (ofEdgeFun G p) = {o, x, y, g}
  · by_cases hq : sources G (ofEdgeFun G q) = ∅
    · have hsrc : sources G m = {o, x, y, g} := by
        dsimp [m]
        rw [← ofEdgeFun_add G p q, sources_add, hp, hq]
        ext z
        simp [Finset.mem_symmDiff]
      have hiff : (¬ CurrentConnected G m o g) ↔ P₁ m ∨ P₂ m := by
        constructor
        · intro hng
          rcases current_disconnect_dichotomy G (fun e => p e + q e)
              hox hoy hog hxy hxg hyg hsrc hng with h1 | h2
          · exact Or.inl ⟨h1.1, h1.2, hng⟩
          · exact Or.inr ⟨h2.1, h2.2, hng⟩
        · rintro (h1 | h2)
          · exact h1.2.2
          · exact h2.2.2
      have hdisj : ¬ (P₁ m ∧ P₂ m) := by
        rintro ⟨h1, h2⟩
        exact h1.2.2 (CurrentConnected.trans G h2.1 h1.2.1)
      by_cases hd : CurrentConnected G m o g <;>
        by_cases h1 : P₁ m <;> by_cases h2 : P₂ m <;>
        simp [hp, hq, m, P₁, P₂, hd, h1, h2] at hiff hdisj ⊢
    · simp [hp, hq]
  · simp [hp]


theorem isingDeltaPairSum_nonneg (β : ℝ) (J : Sym2 V → ℝ)
    (hβ : 0 ≤ β) (hJ : ∀ e, 0 ≤ J e) (o x y g : V) :
    0 ≤ isingDeltaPairSum G β J o x y g := by
  unfold isingDeltaPairSum gatedSourcePairSum
  apply tsum_nonneg
  rintro ⟨p, q⟩
  by_cases hp : sources G (ofEdgeFun G p) = ({o, g} : Finset V) ∆ {x, y} <;>
    by_cases hq : sources G (ofEdgeFun G q) = ∅ <;>
    by_cases hP : CurrentConnected G (ofEdgeFun G (fun e => p e + q e)) o x ∧
      CurrentConnected G (ofEdgeFun G (fun e => p e + q e)) y g ∧
      ¬ CurrentConnected G (ofEdgeFun G (fun e => p e + q e)) o g <;>
    simp [hp, hq, hP]
  exact mul_nonneg
    (Ising.acw_weight_nonneg G β J hβ hJ (ofEdgeFun G p))
    (Ising.acw_weight_nonneg G β J hβ hJ (ofEdgeFun G q))


theorem isingDeltaPairSum_partition_o (β : ℝ) (J : Sym2 V → ℝ)
    {o x y g : V}
    (hox : o ≠ x) (hoy : o ≠ y) (hog : o ≠ g)
    (hxy : x ≠ y) (hxg : x ≠ g) (hyg : y ≠ g) :
    isingDeltaPairSum G β J o x y g =
      ∑ S : Finset V,
        if y ∈ S ∧ g ∈ S ∧ o ∉ S ∧ x ∉ S then
          gatedSourcePairSum G β J (({o, g} : Finset V) ∆ {x, y}) ∅
            (fun m => notConnComp G m o = S)
        else 0 := by
  unfold isingDeltaPairSum
  rw [gatedSourcePairSum_partition G β J (({o, g} : Finset V) ∆ {x, y}) ∅
    (fun m => CurrentConnected G m o x ∧ CurrentConnected G m y g ∧
      ¬ CurrentConnected G m o g) (fun m => notConnComp G m o)]
  apply Finset.sum_congr rfl
  intro S _
  have hc := gatedSourcePairSum_congr_sources G β J
    (({o, g} : Finset V) ∆ {x, y}) ∅
    (fun m => notConnComp G m o = S ∧
      (CurrentConnected G m o x ∧ CurrentConnected G m y g ∧
        ¬ CurrentConnected G m o g))
    (fun m => (y ∈ S ∧ g ∈ S ∧ o ∉ S ∧ x ∉ S) ∧
      notConnComp G m o = S)
    (fun p q hp hq => deltaEvent_notConnComp_iff G
      hox hoy hog hxy hxg hyg S p q hp hq)
  rw [hc]
  by_cases hgood : y ∈ S ∧ g ∈ S ∧ o ∉ S ∧ x ∉ S
  · rw [if_pos hgood]
    apply gatedSourcePairSum_congr_sources G β J
    intro p q hp hq
    simp [hgood]
  · rw [if_neg hgood]
    unfold gatedSourcePairSum
    simp [hgood]


theorem middlePairSum_partition_o (β : ℝ) (J : Sym2 V → ℝ)
    {o x y g : V} (hox : o ≠ x) :
    gatedSourcePairSum G β J {o, x} ∅
        (fun m => CurrentConnected G m y g ∧ ¬ CurrentConnected G m o g) =
      ∑ S : Finset V,
        if y ∈ S ∧ g ∈ S ∧ o ∉ S ∧ x ∉ S then
          gatedSourcePairSum G β J {o, x} ∅
            (fun m => notConnComp G m o = S ∧ CurrentConnected G m y g)
        else 0 := by
  rw [gatedSourcePairSum_partition G β J {o, x} ∅
    (fun m => CurrentConnected G m y g ∧ ¬ CurrentConnected G m o g)
    (fun m => notConnComp G m o)]
  apply Finset.sum_congr rfl
  intro S _
  have hc := gatedSourcePairSum_congr_sources G β J {o, x} ∅
    (fun m => notConnComp G m o = S ∧
      (CurrentConnected G m y g ∧ ¬ CurrentConnected G m o g))
    (fun m => (y ∈ S ∧ g ∈ S ∧ o ∉ S ∧ x ∉ S) ∧
      notConnComp G m o = S ∧ CurrentConnected G m y g)
    (fun p q hp hq => middleEvent_notConnCompO_iff G hox S p q hp hq)
  rw [hc]
  by_cases hgood : y ∈ S ∧ g ∈ S ∧ o ∉ S ∧ x ∉ S
  · rw [if_pos hgood]
    apply gatedSourcePairSum_congr_sources G β J
    intro p q hp hq
    simp [hgood]
  · rw [if_neg hgood]
    unfold gatedSourcePairSum
    simp [hgood]


theorem middlePairSum_partition_g (β : ℝ) (J : Sym2 V → ℝ)
    {o x y g : V} (hox : o ≠ x) :
    gatedSourcePairSum G β J {o, x} ∅
        (fun m => CurrentConnected G m y g ∧ ¬ CurrentConnected G m o g) =
      ∑ S : Finset V,
        if o ∈ S ∧ x ∈ S ∧ y ∉ S ∧ g ∉ S then
          gatedSourcePairSum G β J {o, x} ∅
            (fun m => notConnComp G m g = S)
        else 0 := by
  rw [gatedSourcePairSum_partition G β J {o, x} ∅
    (fun m => CurrentConnected G m y g ∧ ¬ CurrentConnected G m o g)
    (fun m => notConnComp G m g)]
  apply Finset.sum_congr rfl
  intro S _
  have hc := gatedSourcePairSum_congr_sources G β J {o, x} ∅
    (fun m => notConnComp G m g = S ∧
      (CurrentConnected G m y g ∧ ¬ CurrentConnected G m o g))
    (fun m => (o ∈ S ∧ x ∈ S ∧ y ∉ S ∧ g ∉ S) ∧
      notConnComp G m g = S)
    (fun p q hp hq => middleEvent_notConnComp_iff G hox S p q hp hq)
  rw [hc]
  by_cases hgood : o ∈ S ∧ x ∈ S ∧ y ∉ S ∧ g ∉ S
  · rw [if_pos hgood]
    apply gatedSourcePairSum_congr_sources G β J
    intro p q hp hq
    simp [hgood]
  · rw [if_neg hgood]
    unfold gatedSourcePairSum
    simp [hgood]


theorem claim2_ising_gated (β : ℝ) (J : Sym2 V → ℝ)
    (S : Finset V) (g o x : V) (hg : g ∉ S) (ho : o ∈ S) (hx : x ∈ S) :
    gatedSourcePairSum G β J {o, x} ∅ (fun m => notConnComp G m g = S) =
      expectationJ G β (couplingIn J S) {o, x} *
        gatedSourcePairSum G β J ∅ ∅ (fun m => notConnComp G m g = S) := by
  unfold gatedSourcePairSum
  simpa only [ofEdgeFun_add] using claim2_ising G β J S g hg o x ho hx
    (ne_of_gt (Ising.acr_currentSum_empty_pos G β (couplingIn J S)))


theorem sourcePairDisconn_partition_o_self (β : ℝ) (J : Sym2 V → ℝ)
    {o y g : V} (hyg : y ≠ g) :
    sourcePairDisconnSum G β J {y, g} ∅ o g =
      ∑ S : Finset V,
        if y ∈ S ∧ g ∈ S ∧ o ∉ S then
          gatedSourcePairSum G β J {y, g} ∅
            (fun m => notConnComp G m o = S)
        else 0 := by
  have htoGated : sourcePairDisconnSum G β J {y, g} ∅ o g =
      gatedSourcePairSum G β J {y, g} ∅
        (fun m => ¬ CurrentConnected G m o g) := by
    unfold sourcePairDisconnSum gatedSourcePairSum
    apply tsum_congr
    rintro ⟨p, q⟩
    rfl
  rw [htoGated, gatedSourcePairSum_partition G β J {y, g} ∅
    (fun m => ¬ CurrentConnected G m o g) (fun m => notConnComp G m o)]
  apply Finset.sum_congr rfl
  intro S _
  have hc := gatedSourcePairSum_congr_sources G β J {y, g} ∅
    (fun m => notConnComp G m o = S ∧ ¬ CurrentConnected G m o g)
    (fun m => (y ∈ S ∧ g ∈ S ∧ o ∉ S) ∧ notConnComp G m o = S)
    (fun p q hp hq => by
      let m := ofEdgeFun G (fun e => p e + q e)
      have hsrc : sources G m = {y, g} := by
        dsimp [m]
        rw [← ofEdgeFun_add G p q, sources_add, hp, hq]
        ext z
        simp [Finset.mem_symmDiff]
      have hygC : CurrentConnected G m y g :=
        currentConnected_of_sources_pair G (fun e => p e + q e) hyg hsrc
      constructor
      · rintro ⟨hS, hnog⟩
        have hoS : o ∉ S := by
          rw [← hS, mem_notConnComp]
          exact not_not.mpr (CurrentConnected.refl G m o)
        have hgS : g ∈ S := by
          rw [← hS, mem_notConnComp]
          exact hnog
        have hyS : y ∈ S := by
          rw [← hS, mem_notConnComp]
          exact fun hoyC => hnog (CurrentConnected.trans G hoyC hygC)
        exact ⟨⟨hyS, hgS, hoS⟩, hS⟩
      · rintro ⟨⟨_, hgS, _⟩, hS⟩
        refine ⟨hS, ?_⟩
        rw [← mem_notConnComp, hS]
        exact hgS)
  rw [hc]
  by_cases hgood : y ∈ S ∧ g ∈ S ∧ o ∉ S
  · rw [if_pos hgood]
    apply gatedSourcePairSum_congr_sources G β J
    intro p q hp hq
    simp [hgood]
  · rw [if_neg hgood]
    unfold gatedSourcePairSum
    simp [hgood]


theorem middlePairSum_partition_g_self (β : ℝ) (J : Sym2 V → ℝ)
    (o y g : V) :
    gatedSourcePairSum G β J ∅ ∅
        (fun m => CurrentConnected G m y g ∧ ¬ CurrentConnected G m o g) =
      isingDeltaSelfLowerMass G β J o y g := by
  rw [gatedSourcePairSum_partition G β J ∅ ∅
    (fun m => CurrentConnected G m y g ∧ ¬ CurrentConnected G m o g)
    (fun m => notConnComp G m g)]
  unfold isingDeltaSelfLowerMass
  apply Finset.sum_congr rfl
  intro S _
  have hc := gatedSourcePairSum_congr_sources G β J ∅ ∅
    (fun m => notConnComp G m g = S ∧
      (CurrentConnected G m y g ∧ ¬ CurrentConnected G m o g))
    (fun m => (o ∈ S ∧ y ∉ S ∧ g ∉ S) ∧ notConnComp G m g = S)
    (fun p q _ _ => by
      let m := ofEdgeFun G (fun e => p e + q e)
      constructor
      · rintro ⟨hS, hygC, hnog⟩
        have hgS : g ∉ S := by
          rw [← hS, mem_notConnComp]
          exact not_not.mpr (CurrentConnected.refl G m g)
        have hyS : y ∉ S := by
          rw [← hS, mem_notConnComp]
          exact not_not.mpr hygC.symm
        have hoS : o ∈ S := by
          rw [← hS, mem_notConnComp]
          exact fun hgo => hnog hgo.symm
        exact ⟨⟨hoS, hyS, hgS⟩, hS⟩
      · rintro ⟨⟨hoS, hyS, _⟩, hS⟩
        have hygC : CurrentConnected G m y g := by
          have hnot : ¬ y ∈ notConnComp G m g := by rw [hS]; exact hyS
          rw [mem_notConnComp] at hnot
          exact (not_not.mp hnot).symm
        have hnog : ¬ CurrentConnected G m o g := by
          have hmem : o ∈ notConnComp G m g := by rw [hS]; exact hoS
          rw [mem_notConnComp] at hmem
          exact fun hogC => hmem hogC.symm
        exact ⟨hS, hygC, hnog⟩)
  rw [hc]
  by_cases hgood : o ∈ S ∧ y ∉ S ∧ g ∉ S
  · rw [if_pos hgood]
    apply gatedSourcePairSum_congr_sources G β J
    intro p q hp hq
    simp [hgood]
  · rw [if_neg hgood]
    unfold gatedSourcePairSum
    simp [hgood]


theorem ising_delta_bound_cleared_self (β : ℝ) (J : Sym2 V → ℝ)
    (hβ : 0 ≤ β) (hJ : ∀ e, 0 ≤ J e)
    {o y g : V} (hyg : y ≠ g) :
    expectationJ G β J {y, g} *
        sourcePairDisconnSum G β J {y, g} ∅ o g ≥
      isingDeltaSelfLowerMass G β J o y g := by
  let goodO : Finset V → Prop := fun S => y ∈ S ∧ g ∈ S ∧ o ∉ S
  let left : Finset V → ℝ := fun S =>
    gatedSourcePairSum G β J {y, g} ∅ (fun m => notConnComp G m o = S)
  let target : Finset V → ℝ := fun S =>
    gatedSourcePairSum G β J ∅ ∅
      (fun m => notConnComp G m o = S ∧ CurrentConnected G m y g)
  have hclaimSum :
      (∑ S : Finset V, if goodO S then target S else 0) ≤
        expectationJ G β J {y, g} *
          ∑ S : Finset V, if goodO S then left S else 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro S _
    by_cases hgood : goodO S
    · rw [if_pos hgood, if_pos hgood]
      rcases hgood with ⟨hyS, hgS, hoS⟩
      exact claim1_ising_self_cleared G β J hβ hJ S o y g hoS hyS hgS hyg
    · simp [hgood]
  have hdelta : sourcePairDisconnSum G β J {y, g} ∅ o g =
      ∑ S : Finset V, if goodO S then left S else 0 := by
    simpa only [goodO, left] using sourcePairDisconn_partition_o_self G β J hyg
  have hmiddle : gatedSourcePairSum G β J ∅ ∅
      (fun m => CurrentConnected G m y g ∧ ¬ CurrentConnected G m o g) =
      ∑ S : Finset V, if goodO S then target S else 0 := by
    rw [gatedSourcePairSum_partition G β J ∅ ∅
      (fun m => CurrentConnected G m y g ∧ ¬ CurrentConnected G m o g)
      (fun m => notConnComp G m o)]
    apply Finset.sum_congr rfl
    intro S _
    have hc := gatedSourcePairSum_congr_sources G β J ∅ ∅
      (fun m => notConnComp G m o = S ∧
        (CurrentConnected G m y g ∧ ¬ CurrentConnected G m o g))
      (fun m => goodO S ∧ notConnComp G m o = S ∧ CurrentConnected G m y g)
      (fun p q _ _ => by
        let m := ofEdgeFun G (fun e => p e + q e)
        constructor
        · rintro ⟨hS, hygC, hnog⟩
          have hoS : o ∉ S := by
            rw [← hS, mem_notConnComp]
            exact not_not.mpr (CurrentConnected.refl G m o)
          have hgS : g ∈ S := by rw [← hS, mem_notConnComp]; exact hnog
          have hyS : y ∈ S := by
            rw [← hS, mem_notConnComp]
            exact fun hoyC => hnog (CurrentConnected.trans G hoyC hygC)
          exact ⟨⟨hyS, hgS, hoS⟩, hS, hygC⟩
        · rintro ⟨⟨_, hgS, _⟩, hS, hygC⟩
          refine ⟨hS, hygC, ?_⟩
          rw [← mem_notConnComp, hS]
          exact hgS)
    rw [hc]
    by_cases hgood : goodO S
    · rw [if_pos hgood]
      apply gatedSourcePairSum_congr_sources G β J
      intro p q hp hq
      simp [hgood, target]
    · rw [if_neg hgood]
      unfold gatedSourcePairSum
      simp [hgood]
  calc
    expectationJ G β J {y, g} * sourcePairDisconnSum G β J {y, g} ∅ o g =
        expectationJ G β J {y, g} *
          ∑ S : Finset V, if goodO S then left S else 0 := by rw [hdelta]
    _ ≥ ∑ S : Finset V, if goodO S then target S else 0 := hclaimSum
    _ = gatedSourcePairSum G β J ∅ ∅
          (fun m => CurrentConnected G m y g ∧ ¬ CurrentConnected G m o g) :=
      hmiddle.symm
    _ = isingDeltaSelfLowerMass G β J o y g :=
      middlePairSum_partition_g_self G β J o y g


theorem ising_delta_bound_cleared (β : ℝ) (J : Sym2 V → ℝ)
    (hβ : 0 ≤ β) (hJ : ∀ e, 0 ≤ J e)
    {o x y g : V}
    (hox : o ≠ x) (hoy : o ≠ y) (hog : o ≠ g)
    (hxy : x ≠ y) (hxg : x ≠ g) (hyg : y ≠ g) :
    expectationJ G β J {y, g} * isingDeltaPairSum G β J o x y g ≥
      isingDeltaLowerMass G β J o x y g := by
  let my := expectationJ G β J {y, g}
  let goodO : Finset V → Prop := fun S => y ∈ S ∧ g ∈ S ∧ o ∉ S ∧ x ∉ S
  let goodG : Finset V → Prop := fun S => o ∈ S ∧ x ∈ S ∧ y ∉ S ∧ g ∉ S
  let left : Finset V → ℝ := fun S =>
    gatedSourcePairSum G β J (({o, g} : Finset V) ∆ {x, y}) ∅
      (fun m => notConnComp G m o = S)
  let target : Finset V → ℝ := fun S =>
    gatedSourcePairSum G β J {o, x} ∅
      (fun m => notConnComp G m o = S ∧ CurrentConnected G m y g)
  let atGhost : Finset V → ℝ := fun S =>
    gatedSourcePairSum G β J {o, x} ∅ (fun m => notConnComp G m g = S)
  have hsrc : (({o, g} : Finset V) ∆ {x, y}) =
      ({y, g} : Finset V) ∆ {o, x} :=
    deltaSource_comm hox hoy hog hxy hxg hyg
  have hclaimSum :
      (∑ S : Finset V, if goodO S then target S else 0) ≤
        my * ∑ S : Finset V, if goodO S then left S else 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro S _
    by_cases hgood : goodO S
    · rw [if_pos hgood, if_pos hgood]
      rcases hgood with ⟨hyS, hgS, hoS, hxS⟩
      have hc := claim1_ising_unconditional_cleared G β J hβ hJ
        S o x y g hoS hxS hyS hgS hyg
      change target S ≤ my * left S
      dsimp only [target, left, my]
      rw [hsrc]
      exact hc
    · simp [hgood]
  have hdelta : isingDeltaPairSum G β J o x y g =
      ∑ S : Finset V, if goodO S then left S else 0 := by
    simpa only [goodO, left] using
      isingDeltaPairSum_partition_o G β J hox hoy hog hxy hxg hyg
  have hmiddleO :
      gatedSourcePairSum G β J {o, x} ∅
          (fun m => CurrentConnected G m y g ∧ ¬ CurrentConnected G m o g) =
        ∑ S : Finset V, if goodO S then target S else 0 := by
    simpa only [goodO, target] using middlePairSum_partition_o G β J hox
  have hmiddleG :
      gatedSourcePairSum G β J {o, x} ∅
          (fun m => CurrentConnected G m y g ∧ ¬ CurrentConnected G m o g) =
        ∑ S : Finset V, if goodG S then atGhost S else 0 := by
    simpa only [goodG, atGhost] using middlePairSum_partition_g G β J hox
  have hclaim2 :
      (∑ S : Finset V, if goodG S then atGhost S else 0) =
        isingDeltaLowerMass G β J o x y g := by
    unfold isingDeltaLowerMass
    apply Finset.sum_congr rfl
    intro S _
    by_cases hgood : goodG S
    · rw [if_pos hgood, if_pos (by simpa only [goodG] using hgood)]
      rcases hgood with ⟨hoS, hxS, hyS, hgS⟩
      dsimp only [atGhost]
      exact claim2_ising_gated G β J S g o x hgS hoS hxS
    · rw [if_neg hgood, if_neg (by simpa only [goodG] using hgood)]
  calc
    expectationJ G β J {y, g} * isingDeltaPairSum G β J o x y g =
        my * ∑ S : Finset V, if goodO S then left S else 0 := by rw [hdelta]
    _ ≥ ∑ S : Finset V, if goodO S then target S else 0 := hclaimSum
    _ = gatedSourcePairSum G β J {o, x} ∅
          (fun m => CurrentConnected G m y g ∧ ¬ CurrentConnected G m o g) := hmiddleO.symm
    _ = ∑ S : Finset V, if goodG S then atGhost S else 0 := hmiddleG
    _ = isingDeltaLowerMass G β J o x y g := hclaim2


theorem ising_delta_bound (β : ℝ) (J : Sym2 V → ℝ)
    (hβ : 0 ≤ β) (hJ : ∀ e, 0 ≤ J e)
    {o x y g : V}
    (hox : o ≠ x) (hoy : o ≠ y) (hog : o ≠ g)
    (hxy : x ≠ y) (hxg : x ≠ g) (hyg : y ≠ g)
    (hmy : 0 < expectationJ G β J {y, g}) :
    isingDeltaPairSum G β J o x y g ≥
      (expectationJ G β J {y, g})⁻¹ * isingDeltaLowerMass G β J o x y g := by
  have h := ising_delta_bound_cleared G β J hβ hJ hox hoy hog hxy hxg hyg
  have hm := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hmy.le)
  calc
    (expectationJ G β J {y, g})⁻¹ * isingDeltaLowerMass G β J o x y g ≤
        (expectationJ G β J {y, g})⁻¹ *
          (expectationJ G β J {y, g} * isingDeltaPairSum G β J o x y g) := hm
    _ = isingDeltaPairSum G β J o x y g := by
      rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hmy), one_mul]

end Sharpness
end StatMech
