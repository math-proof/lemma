module
public import Theorem.Analysis.MeasureTheory.Section_1_2_1.Part15
public import Theorem.Analysis.MeasureTheory.Section_1_2_2.Part3
public import Abbrev.Prop.SetEuclideanSpace'
@[expose] public section

open BoundedInterval


noncomputable def inner_measure {d:ℕ} {E: Set (EuclideanSpace' d)} (hE: Bornology.IsBounded E) : ℝ := (Lebesgue_measure hE.inElementary.choose).toReal - (Lebesgue_measure (hE.inElementary.choose \ E)).toReal

def IsFσ  {X:Type*} [TopologicalSpace X] (s : Set X) : Prop :=
  ∃ T : Set (Set X), (∀ t ∈ T, IsClosed t) ∧ T.Countable ∧ s = ⋃₀ T

open Pointwise

/-- Exercise 1.2.24(i) (Lebesgue measure as the completion of elementary measure). -/
def IsElementary.ae_equiv {d:ℕ} {A: Set (EuclideanSpace' d)} (_hA: IsElementary A):
Setoid (Set A) := {
   r E F := IsNull (Subtype.val '' (_root_.symmDiff E F))
   iseqv := by
     constructor
     · intro E
       simp [IsNull, Lebesgue_outer_measure.of_empty]
     · intro E F h
       rwa [symmDiff_comm]
     · intro E F G hEF hFG
       let S : Fin 2 → Set (EuclideanSpace' d) :=
         ![Subtype.val '' (_root_.symmDiff E F), Subtype.val '' (_root_.symmDiff F G)]
       have h := Lebesgue_outer_measure.finite_union_le S
       simp [S, Fin.sum_univ_two, show Lebesgue_outer_measure _ = 0 from hEF,
         show Lebesgue_outer_measure _ = 0 from hFG] at h
       exact le_antisymm ((Lebesgue_outer_measure.mono
         ((Set.image_mono (symmDiff_triangle E F G)).trans
           ((Set.image_union ..).subset.trans (Set.union_subset
             (Set.subset_iUnion S (0 : Fin 2)) (Set.subset_iUnion S (1 : Fin 2)))))).trans h)
         (Lebesgue_outer_measure.nonneg _)
}

def IsElementary.ae_subsets {d:ℕ} {A: Set (EuclideanSpace' d)} (hA: IsElementary A) := Quotient hA.ae_equiv

def IsElementary.ae_quot {d:ℕ} {A: Set (EuclideanSpace' d)} (hA: IsElementary A) (E: Set A): hA.ae_subsets := Quotient.mk' (s := hA.ae_equiv) E

noncomputable def IsElementary.ae_elem {d:ℕ} {A: Set (EuclideanSpace' d)} (hA: IsElementary A) : Set hA.ae_subsets := { E | ∃ F: Set A, IsElementary (Subtype.val '' F) ∧ hA.ae_quot F = E }

noncomputable def IsElementary.ae_measurable {d:ℕ} {A: Set (EuclideanSpace' d)} (hA: IsElementary A) : Set hA.ae_subsets := { E | ∃ F: Set A, LebesgueMeasurable (Subtype.val '' F) ∧ hA.ae_quot F = E }

noncomputable def IsElementary.ae_measure {d:ℕ} {A: Set (EuclideanSpace' d)} (hA: IsElementary A) (E: hA.ae_measurable) : ℝ := (Lebesgue_measure (Subtype.val '' E.property.choose)).toReal

noncomputable def IsElementary.ae_elem_measure {d:ℕ} {A: Set (EuclideanSpace' d)} (hA: IsElementary A) (E: hA.ae_elem) : ℝ := E.property.choose_spec.1.measure

