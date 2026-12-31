module
public import Initialize.Tactic.Attr.Basic
public import Lemma.List.Map_Length.eq.Replicate.GeLength.All_EqLength
open List
public section


@[path]
private lemma main
  {i n : ℕ}
  {s : List (List α)}
-- given
  (h₀ : ∀ l ∈ s, l.length = n)
  (h₁ : s.length ≥ i) :
-- imply
  (s.take i).flatten.length = i * n := by
-- proof
  rw [List.length_flatten]
  rw [Map_Length.eq.Replicate.GeLength.All_EqLength (by assumption) (by assumption), List.sum_replicate]
  rfl


-- created on 2025-06-13
-- updated on 2026-11-29
