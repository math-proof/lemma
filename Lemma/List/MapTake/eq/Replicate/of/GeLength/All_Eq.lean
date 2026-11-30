module
public import Initialize.Tactic.Attr.Basic
public import Theorem.List.Eq_Replicate.is.EqLength.All_Eq
open List
public section


@[path]
private lemma main
  {n : ℕ}
  {s : List (List α)}
-- given
  (h₀ : ∀ l ∈ s, l.length = n)
  (h₁ : s.length ≥ i) :
-- imply
  (s.take i).map List.length = List.replicate i n := by
-- proof
  refine Eq_Replicate.of.EqLength.All_Eq ?_ ?_
  ·
    simp [h₁]
  ·
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨l, ⟨hl_mem, rfl⟩⟩ := hx
    apply h₀ l
    apply List.mem_of_mem_take hl_mem


-- created on 2025-06-14
-- updated on 2026-11-29
