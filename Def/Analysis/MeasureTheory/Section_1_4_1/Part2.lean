module
public import Mathlib.Order.BooleanAlgebra.Defs
public import Def.Analysis.MeasureTheory.Section_1_3_5.Part3
public import Def.Analysis.MeasureTheory.Section_1_4_1
public import Instance.OrderTop.ConcreteBooleanAlgebra
public import Instance.OrderBot.ConcreteBooleanAlgebra
public import Abbrev.Prop.SetEuclideanSpace'


@[expose] public section

@[instance_reducible]
def EuclideanSpace'.elementary_boolean_algebra (d:ℕ) : ConcreteBooleanAlgebra (EuclideanSpace' d) :=
  {
    measurable := fun E => IsElementary E ∨ IsElementary Eᶜ
    empty_mem := Or.inl (IsElementary.empty d)
    compl_mem := fun E hE => by simpa only [compl_compl] using hE.symm
    union_mem := by
      intro E F he hf
      rcases he with he | he <;> rcases hf with hf | hf
      · exact Or.inl (he.union hf)
      · right
        rw [show (E ∪ F)ᶜ = Fᶜ \ E by ext; simp; tauto]
        exact hf.sdiff he
      · right
        rw [show (E ∪ F)ᶜ = Eᶜ \ F by ext; simp]
        exact he.sdiff hf
      · right
        rw [Set.compl_union]
        exact he.inter hf
  }

/-- Example 1.4.4 (Jordan algebra) -/
@[instance_reducible]
def JordanMeasurable.boolean_algebra (d:ℕ) : ConcreteBooleanAlgebra (EuclideanSpace' d) :=
  {
    measurable := fun E => JordanMeasurable E ∨ JordanMeasurable Eᶜ
    empty_mem := Or.inl (JordanMeasurable.empty d)
    compl_mem := fun E hE => by simpa only [compl_compl] using hE.symm
    union_mem := by
      intro E F he hf
      rcases he with he | he <;> rcases hf with hf | hf
      · exact Or.inl (he.union hf)
      · right
        rw [show (E ∪ F)ᶜ = Fᶜ \ E by ext; simp; tauto]
        exact hf.sdiff he
      · right
        rw [show (E ∪ F)ᶜ = Eᶜ \ F by ext; simp]
        exact he.sdiff hf
      · right
        rw [Set.compl_union]
        exact he.inter hf
  }

def JordanMeasurable.gt_elementary_boolean_algebra (d:ℕ) :
  JordanMeasurable.boolean_algebra d ≥ EuclideanSpace'.elementary_boolean_algebra d := by
  intro E hE
  rcases hE with h | h
  · exact Or.inl h.jordanMeasurable
  · exact Or.inr h.jordanMeasurable

/-- Example 1.4.5 (Lebesgue algebra) -/
def LebesgueMeasurable.boolean_algebra (d:ℕ) : ConcreteBooleanAlgebra (EuclideanSpace' d) :=
  {
    measurable := fun E => LebesgueMeasurable E
    empty_mem := LebesgueMeasurable.empty
    compl_mem := fun _ hE => hE.complement
    union_mem := fun _ _ hE hF => hE.union hF
  }

def LebesgueMeasurable.gt_jordan_boolean_algebra (d:ℕ) :
  LebesgueMeasurable.boolean_algebra d ≥ JordanMeasurable.boolean_algebra d := by
  intro E hE
  rcases hE with h | h
  · exact Jordan_measurable.lebesgue h
  · have hL : LebesgueMeasurable Eᶜᶜ := (Jordan_measurable.lebesgue h).complement
    rw [compl_compl] at hL
    exact hL

/-- Example 1.4.6 (Null algebra) -/
def IsNull.boolean_algebra (d:ℕ) : ConcreteBooleanAlgebra (EuclideanSpace' d) :=
  {
    measurable := fun E => IsNull E ∨ IsNull Eᶜ
    empty_mem := Or.inl Lebesgue_measure.empty
    compl_mem := fun E hE => by simpa only [compl_compl] using hE.symm
    union_mem := fun E F hE hF => by
      rcases hE with hE | hE <;> rcases hF with hF | hF
      · refine Or.inl ?_
        have hle : Lebesgue_outer_measure (E ∪ F) ≤
            Lebesgue_outer_measure E + Lebesgue_outer_measure F := by
          have h_union : (⋃ i : Fin 2, if i = 0 then E else F) = E ∪ F := by
            ext x
            simp [Fin.exists_fin_two]
          simpa [h_union, Fin.sum_univ_two] using
            Lebesgue_outer_measure.finite_union_le (fun i : Fin 2 => if i = 0 then E else F)
        simp [hE, hF] at hle
        exact le_antisymm hle (Lebesgue_outer_measure.nonneg _)
      · refine Or.inr (IsNull.subset hF ?_)
        intro x hx
        exact fun h => hx (Or.inr h)
      · refine Or.inr (IsNull.subset hE ?_)
        intro x hx
        exact fun h => hx (Or.inl h)
      · refine Or.inr (IsNull.subset hE ?_)
        intro x hx
        exact fun h => hx (Or.inl h)
  }

def IsNull.lt_lebesgue_boolean_algebra (d:ℕ) :
  IsNull.boolean_algebra d ≤ LebesgueMeasurable.boolean_algebra d := by
  intro E hE
  rcases hE with h | h
  · exact IsNull.measurable h
  · have hL : LebesgueMeasurable Eᶜᶜ := (IsNull.measurable h).complement
    rw [compl_compl] at hL
    exact hL

/-- Exercise 1.4.2 (Restriction) -/
def ConcreteBooleanAlgebra.restrict {X:Type*} (B: ConcreteBooleanAlgebra X) (A:Set X) : ConcreteBooleanAlgebra A :=
  {
    measurable := fun E => ∃ E' : Set X, B.measurable E' ∧ E = Subtype.val ⁻¹' E'
    empty_mem := ⟨∅, B.empty_mem, by simp⟩
    compl_mem := fun E ⟨E', hE', hE⟩ =>
      ⟨E'ᶜ, B.compl_mem E' hE', by simp [hE]⟩
    union_mem := fun E F ⟨E', hE', hE⟩ ⟨F', hF', hF⟩ =>
      ⟨E' ∪ F', B.union_mem E' F' hE' hF', by simp [hE, hF]⟩
  }

def IsPartition {I X:Type*} (parts: I → Set X) : Prop := (Set.PairwiseDisjoint Set.univ parts) ∧ (⋃ i, parts i = Set.univ)

/-- Example 1.4.7 (Atomic algebra) -/
@[instance_reducible]
def IsPartition.to_ConcreteBooleanAlgebra {I X: Type*} {atoms: I → Set X} (h_part: IsPartition atoms) : ConcreteBooleanAlgebra X :=
  {
    measurable := fun E => ∃ J: Set I, E = ⋃ i ∈ J, atoms i
    empty_mem := ⟨∅, by simp⟩
    compl_mem := by
      rintro _ ⟨J, rfl⟩
      refine ⟨Jᶜ, ?_⟩
      ext x
      simp only [Set.mem_compl_iff, Set.mem_iUnion]
      constructor
      · intro hx
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (h_part.2.symm ▸ Set.mem_univ x : x ∈ ⋃ i, atoms i)
        exact ⟨i, fun hij => hx ⟨i, hij, hi⟩, hi⟩
      · rintro ⟨i, hi, hxi⟩ ⟨j, hj, hxj⟩
        exact Set.disjoint_left.mp (h_part.1 (Set.mem_univ i) (Set.mem_univ j)
          (fun e => hi (e.symm ▸ hj))) hxi hxj
    union_mem := by
      rintro _ _ ⟨J, rfl⟩ ⟨K, rfl⟩
      exact ⟨J ∪ K, (Set.biUnion_union ..).symm⟩
  }

def IsPartition.discrete (X:Type*) : IsPartition (fun x:X ↦ {x}) := by
  refine ⟨?_, ?_⟩
  · intro x _ y _ hxy
    exact Set.disjoint_singleton.mpr hxy
  · ext x
    simp [Set.mem_iUnion]

def IsPartition.trivial (X:Type*) : IsPartition (fun (x:Unit) ↦ (Set.univ: Set X)) := by
  refine ⟨?_, ?_⟩
  · intro a _ b _ hne
    exact (hne (Subsingleton.elim a b)).elim
  · ext x
    constructor
    · intro _
      trivial
    · intro _
      exact Set.mem_iUnion.mpr ⟨(), Set.mem_univ x⟩

def IsPartition.finer_than {I J X:Type*} {parts_I: I → Set X} {parts_J: J → Set X}
  (_: IsPartition parts_I) (_: IsPartition parts_J) : Prop :=
  ∀ i:I, ∃ j:J, parts_I i ⊆ parts_J j

/-- A variant of {name}`DyadicCube` with {name}`BoundedInterval.Ico` intervals -/
noncomputable def DyadicCube' {d:ℕ} (n:ℤ) (a: Fin d → ℤ) : Box d := { side := fun i ↦ BoundedInterval.Ico (a i/2^n) ((a i + 1)/2^n) }

def DyadicCube'.partition (d n : ℕ) : IsPartition (fun a : Fin d → ℤ => (DyadicCube' n a).toSet) := by
  have mem (x : EuclideanSpace' d) (a : Fin d → ℤ) :
      x ∈ (DyadicCube' n a).toSet ↔ a = fun i => ⌊x i * (2 : ℝ) ^ (n : ℤ)⌋ := by
    rw [Box.mem_toSet, funext_iff]
    apply forall_congr'
    intro i
    change ((a i : ℝ) / 2 ^ (n : ℤ) ≤ x i ∧ x i < (a i + 1 : ℝ) / 2 ^ (n : ℤ)) ↔ _
    have h : (0 : ℝ) < 2 ^ (n : ℤ) := by positivity
    rw [div_le_iff₀ h, lt_div_iff₀ h, eq_comm, Int.floor_eq_iff]
  constructor
  · intro a _ b _ hab
    exact Set.disjoint_left.mpr fun x hx hy => hab (((mem x a).mp hx).trans ((mem x b).mp hy).symm)
  · ext x
    simp [mem]

noncomputable def DyadicCube'.boolean_algebra (d n:ℕ) : ConcreteBooleanAlgebra (EuclideanSpace' d) :=
  (DyadicCube'.partition d n).to_ConcreteBooleanAlgebra

def IsPartition.relabels {I J X:Type*} {parts_I: I → Set X} (_: IsPartition parts_I) {parts_J : J → Set X} (_: IsPartition parts_J) : Prop := ∃ e : I ≃ J, ∀ i:I, parts_I i = parts_J (e i)

def IsPartition.no_empty {I X:Type*} {parts: I → Set X} (_: IsPartition parts) : Prop := ∀ i:I, parts i ≠ ∅

def ConcreteBooleanAlgebra.isAtomic {X:Type*} (B: ConcreteBooleanAlgebra X) : Prop :=
  ∃ (I:Type*) (parts: I → Set X) (hI:IsPartition parts), B = hI.to_ConcreteBooleanAlgebra

