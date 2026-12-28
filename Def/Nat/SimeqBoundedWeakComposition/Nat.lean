module
public import Theorem.Combinatorics.Enumerative.IntegerCompositions.Part11
@[expose] public section
open AlgebraicCombinatorics


/-- Bijection between binary k-strings with n ones and n-element subsets of Fin k. -/
def Nat.binaryStringEquiv (k n : ℕ) :
    BoundedWeakComposition n k 2 ≃ {s : Finset (Fin k) // s.card = n} :=
  Equiv.mk
    (fun ⟨f, hf⟩ =>
      (⟨Finset.univ.filter (fun i => f i = 1), by
        rw [← hf, sum_fin2_eq_card_support]⟩ : {s : Finset (Fin k) // s.card = n}))
    (fun ⟨s, hs⟩ =>
      (⟨fun i => if i ∈ s then 1 else 0, by
        rw [sum_fin2_eq_card_support, ← hs]
        congr 1
        ext i
        constructor
        · intro hi
          have hi' : (if i ∈ s then (1 : Fin 2) else 0) = 1 := (Finset.mem_filter.mp hi).2
          split_ifs at hi' with hmem
          · exact hmem
          · cases hi'
        · intro hi
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, ite_eq_left hi⟩⟩ :
        BoundedWeakComposition n k 2))
    (fun ⟨f, hf⟩ => by
      apply Subtype.ext
      funext i
      change (if i ∈ Finset.univ.filter (fun j => f j = 1) then (1 : Fin 2) else 0) = f i
      rcases fin2_eq_zero_or_one (f i) with h | h
      · have hnot : i ∉ Finset.univ.filter (fun j => f j = 1) := by
          intro hi
          exact Fin.zero_ne_one (h ▸ (Finset.mem_filter.mp hi).2)
        rw [ite_eq_right hnot, h]
      · have hmem : i ∈ Finset.univ.filter (fun j => f j = 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
        rw [ite_eq_left hmem, h])
    (fun ⟨s, hs⟩ => by
      apply Subtype.ext
      ext i
      constructor
      · intro hi
        have hi' : (if i ∈ s then (1 : Fin 2) else 0) = 1 := (Finset.mem_filter.mp hi).2
        split_ifs at hi' with hmem
        · exact hmem
        · cases hi'
      · intro hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, ite_eq_left hi⟩)
