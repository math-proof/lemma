module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Data.Finset.Max

@[expose] public section

/-- The first index attaining the maximum of a nonempty vector.
Named `Argmax` because Mathlib already defines `argmax`. -/
noncomputable def Function.Argmax {n : ℕ} {α : Type*} [NeZero n] [LinearOrder α]
    (x : Fin n → α) : Fin n :=
  (Finset.univ.filter fun i => ∀ j, x j ≤ x i).min' (by
    obtain ⟨i, hi⟩ := Finite.exists_max x
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
