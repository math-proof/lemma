module
public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.Order.BooleanAlgebra.Defs
public import Def.Analysis.MeasureTheory.Section_1_3_5.Part3
public import Def.Analysis.MeasureTheory.Section_1_4_1.Part3
public import Instance.SupSet.ConcreteBooleanAlgebra
public import Def.Analysis.MeasureTheory.Section_1_4_2.Part2


public section

/-- Exercise 1.4.11 -/
theorem LebesgueMeasurable.boolean_algebra.isSigmaAlgebra (d:ℕ) : (LebesgueMeasurable.boolean_algebra d).isSigmaAlgebra :=
  fun E hE => LebesgueMeasurable.countable_union hE

theorem IsNull.boolean_algebra.isSigmaAlgebra (d : ℕ) :
    (IsNull.boolean_algebra d).isSigmaAlgebra := by
  intro E hE
  by_cases h : ∀ n, IsNull (E n)
  · left
    have hle := Lebesgue_outer_measure.union_le E
    have hz : ∀ n, Lebesgue_outer_measure (E n) = 0 := h
    exact le_antisymm (by simpa [hz] using hle) (Lebesgue_outer_measure.nonneg _)
  · obtain ⟨n, hn⟩ := not_forall.mp h
    right
    exact IsNull.subset ((hE n).resolve_left hn) (Set.compl_subset_compl.mpr (Set.subset_iUnion E n))
