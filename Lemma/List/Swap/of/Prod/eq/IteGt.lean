module
public import Initialize.Tactic.Attr.Basic
public import Lemma.List.Swap
open List
public section


@[path]
private lemma main
  {i j i' j' : ℕ}
-- given
  (h : (⟨i', j'⟩ : ℕ × ℕ) = if i > j then
    ⟨j, i⟩
  else
    ⟨i, j⟩)
  (s : List α) :
-- imply
  s.swap i' j' = s.swap i j := by
-- proof
  split at h <;>
  ·
    injection h with h_i h_j
    simp_all [Swap]


-- created on 2025-06-21
-- updated on 2026-11-29
