module
public import Initialize.Tactic.Attr.Basic
public import Theorem.List.CartesianProductNil.eq.ListNil
open List
public section


@[path]
private lemma main
  {x₀ : ℕ}
  {x s : List ℕ}
-- given
  (h : (x₀ :: x) ∈ s.cartesianProduct) :
-- imply
  s.length > 0 := by
-- proof
  by_contra h'
  simp at h'
  rw [h'] at h
  rw [CartesianProductNil.eq.ListNil] at h
  simp at h


-- created on 2025-06-14
-- updated on 2026-11-29
