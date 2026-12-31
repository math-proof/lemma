import Mathlib
import Initialize.Tactic.Attr.Basic
import Def.v1.Atlas.Buildings.code.Reflection.WallSeparation
open Set HyperplaneArrangement
open scoped InnerProductSpace


/--
[complement_mem_halfSpace](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Reflection/WallSeparation.lean)
-/
@[path]
private lemma complement_mem_halfSpace
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  {arr : HyperplaneArrangement E}
  {x : E}
  {η : AffineHyperplane E}
-- given
  (hx : x ∈ arr.complement)
  (hη : η ∈ arr.hyperplanes) :
-- imply
  x ∈ η.positiveHalfSpace ∨ x ∈ η.negativeHalfSpace := by
-- proof
  simp only [HyperplaneArrangement.complement, Set.mem_diff, Set.mem_univ, true_and,
    HyperplaneArrangement.unionSet] at hx
  have hx' : x ∉ η.carrier := by
    intro habs
    exact hx (Set.mem_biUnion hη habs)
  simp only [AffineHyperplane.carrier, AffineHyperplane.positiveHalfSpace,
    AffineHyperplane.negativeHalfSpace, Set.mem_setOf_eq] at hx' ⊢
  exact lt_or_gt_of_ne (Ne.symm hx')

/--
[positiveHalfSpace_isOpen](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Reflection/WallSeparation.lean)
-/
@[path]
private lemma positiveHalfSpace_isOpen
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  {arr : HyperplaneArrangement E}
  {η : AffineHyperplane E} :
-- imply
  IsOpen η.positiveHalfSpace :=
-- proof
  sorry
private lemma negativeHalfSpace_isOpen
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  {arr : HyperplaneArrangement E}
  {η : AffineHyperplane E} :
-- imply
  IsOpen η.negativeHalfSpace := by
-- proof
  apply isOpen_lt
  exact continuous_const.inner continuous_id
  exact continuous_const

/--
[halfSpaces_disjoint](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Reflection/WallSeparation.lean)
-/
@[path]
private lemma halfSpaces_disjoint
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  {arr : HyperplaneArrangement E}
  {η : AffineHyperplane E} :
-- imply
  Disjoint η.positiveHalfSpace η.negativeHalfSpace := by
-- proof
  rw [Set.disjoint_iff]
  intro z ⟨hz1, hz2⟩
  simp only [AffineHyperplane.positiveHalfSpace, AffineHyperplane.negativeHalfSpace,
    Set.mem_setOf_eq] at hz1 hz2
  linarith

/--
[negativeHalfSpace_convex](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Reflection/WallSeparation.lean)
-/
@[path]
private lemma negativeHalfSpace_convex
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  {arr : HyperplaneArrangement E}
  {η : AffineHyperplane E} :
-- imply
  Convex ℝ η.negativeHalfSpace := by
-- proof
  intro x hx y hy a b ha hb hab
  simp only [AffineHyperplane.negativeHalfSpace, Set.mem_setOf_eq] at *
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  obtain rfl | ha_pos := eq_or_lt_of_le ha
  · simp at hab; subst hab; simp; linarith
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · simp at hab; subst hab; simp; linarith
    · have h1 := mul_lt_mul_of_pos_left hx ha_pos
      have h2 := mul_lt_mul_of_pos_left hy hb_pos
      have h3 : a * η.offset + b * η.offset = η.offset := by
        have := congr_arg (· * η.offset) hab; simp [add_mul] at this; linarith
      linarith

/--
[connected_subset_in_positive](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Reflection/WallSeparation.lean)
-/
@[path]
private lemma connected_subset_in_positive
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  {arr : HyperplaneArrangement E}
  {S : Set E}
  {η : AffineHyperplane E}
  {x : E}
-- given
  (hS : IsPreconnected S)
  (hcomp : S ⊆ arr.complement)
  (hη : η ∈ arr.hyperplanes)
  (hx : x ∈ S)
  (hxp : x ∈ η.positiveHalfSpace) :
-- imply
  S ⊆ η.positiveHalfSpace := by
-- proof
  sorry
private lemma connected_subset_in_negative
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  {arr : HyperplaneArrangement E}
  {S : Set E}
  {η : AffineHyperplane E}
  {x : E}
-- given
  (hS : IsPreconnected S)
  (hcomp : S ⊆ arr.complement)
  (hη : η ∈ arr.hyperplanes)
  (hx : x ∈ S)
  (hxn : x ∈ η.negativeHalfSpace) :
-- imply
  S ⊆ η.negativeHalfSpace := by
-- proof
  sorry
private lemma chamber_subset_halfSpace
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  {arr : HyperplaneArrangement E}
  {C : arr.Chamber}
  {η : AffineHyperplane E}
-- given
  (hη : η ∈ arr.hyperplanes) :
-- imply
  C.set ⊆ η.positiveHalfSpace ∨ C.set ⊆ η.negativeHalfSpace := by
-- proof
  obtain ⟨⟨x, hx⟩, _⟩ := C.isConnected
  have hx_comp := C.subset_complement hx
  obtain hxp | hxn := complement_mem_halfSpace hx_comp hη
  · left
    exact connected_subset_in_positive C.isConnected.isPreconnected C.subset_complement hη hx hxp
  · right
    exact connected_subset_in_negative C.isConnected.isPreconnected C.subset_complement hη hx hxn

/--
[sameSide_or_separated](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Reflection/WallSeparation.lean)
-/
@[path]
private lemma sameSide_or_separated
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  {arr : HyperplaneArrangement E}
  {C D : arr.Chamber}
  {η : AffineHyperplane E}
-- given
  (hη : η ∈ arr.hyperplanes) :
-- imply
  SameSide η hη C D ∨ SeparatesChambers η hη C D := by
-- proof
  sorry
private lemma mem_chamber_of_same_signs
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  {arr : HyperplaneArrangement E}
  {C : arr.Chamber}
  {x : E}
-- given
  (_hx : x ∈ arr.complement)
  (hsigns : ∀ η ∈ arr.hyperplanes, (C.set ⊆ η.positiveHalfSpace → x ∈ η.positiveHalfSpace) ∧ (C.set ⊆ η.negativeHalfSpace → x ∈ η.negativeHalfSpace)) :
-- imply
  x ∈ C.set := by
-- proof
  sorry
private lemma chambers_eq_of_sameSide
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  {arr : HyperplaneArrangement E}
  {C D : arr.Chamber}
-- given
  (hsame : ∀ η ∈ arr.hyperplanes, ∀ hη : η ∈ arr.hyperplanes, SameSide η hη C D) :
-- imply
  C.set = D.set := by
-- proof
  sorry
private lemma chamber_not_both_sides
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  {arr : HyperplaneArrangement E}
  {C : arr.Chamber}
  {η : AffineHyperplane E}
-- given
  (hpos : C.set ⊆ η.positiveHalfSpace)
  (hneg : C.set ⊆ η.negativeHalfSpace) :
-- imply
  False := by
-- proof
  obtain ⟨⟨c, hc⟩, _⟩ := C.isConnected
  have := hpos hc
  have := hneg hc
  simp only [AffineHyperplane.positiveHalfSpace, AffineHyperplane.negativeHalfSpace,
    Set.mem_setOf_eq] at *
  linarith

/--
[adjacent_separated_by_unique_wall](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Reflection/WallSeparation.lean)
-/
@[path]
private lemma adjacent_separated_by_unique_wall
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  {arr : HyperplaneArrangement E}
  {C D : arr.Chamber}
  {η : AffineHyperplane E}
  {hη : η ∈ arr.hyperplanes}
  {ξ : AffineHyperplane E}
  {hξ : ξ ∈ arr.hyperplanes}
-- given
  (hadj : AdjacentAlong C D η hη)
  (hsep : SeparatesChambers ξ hξ C D) :
-- imply
  ξ = η := by
-- proof
  sorry
private lemma exactly_one_wall_adjacent
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  {arr : HyperplaneArrangement E}
  {C D : arr.Chamber}
  {η : AffineHyperplane E}
  {hη : η ∈ arr.hyperplanes}
-- given
  (hne : C.set ≠ D.set)
  (hsep : SeparatesChambers η hη C D)
  (huniq : ∀ ξ ∈ arr.hyperplanes, ∀ hξ : ξ ∈ arr.hyperplanes, SeparatesChambers ξ hξ C D → ξ = η) :
-- imply
  AdjacentAlong C D η hη := by
-- proof
  sorry
private lemma carrier_isClosed
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  {arr : HyperplaneArrangement E}
  {η : AffineHyperplane E} :
-- imply
  IsClosed η.carrier :=
-- proof
  isClosed_eq (continuous_const.inner continuous_id) continuous_const

/--
[complement_isOpen](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Reflection/WallSeparation.lean)
-/
@[path]
private lemma complement_isOpen
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  {arr : HyperplaneArrangement E}
-- given
  (hlf : arr.IsLocallyFinite) :
-- imply
  IsOpen arr.complement := by
-- proof
  sorry
private lemma chamber_isOpen
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  {arr : HyperplaneArrangement E}
  {C : arr.Chamber}
-- given
  (hlf : arr.IsLocallyFinite) :
-- imply
  IsOpen C.set := by
-- proof
  sorry


-- created on 2026-10-23
-- updated on 2026-12-31
