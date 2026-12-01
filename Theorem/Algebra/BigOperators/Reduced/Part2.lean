module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Data.Finset.Max
public import Def.Algebra.BigOperators.Reduced.Part2

@[expose] public section

theorem ReducedArgMax.le {α : Type*} [LinearOrder α] [Fintype α] [Nonempty α] (v : α → ℝ) (j : α) :
    v j ≤ v (ReducedArgMax v) := by
  have h : ReducedArgMax v ∈ Finset.univ.filter fun i => ∀ j, v j ≤ v i :=
    Finset.min'_mem _ _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact h j

theorem ReducedArgMax.le_of_forall_le {α : Type*} [LinearOrder α] [Fintype α] [Nonempty α]
    (v : α → ℝ) {i : α} (hi : ∀ j, v j ≤ v i) : ReducedArgMax v ≤ i :=
  Finset.min'_le _ _ (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hi)
