import Lemma.List.EqCons_Tail.of.NeLength_0
open List


@[path]
private lemma main
  [Mul α] [One α]
  {s : List α}
-- given
  (h₀ : s.length ≠ 0) :
-- imply
  s.prod = s[0] * s.tail.prod := by
-- proof
  have h_prod : (s.get ⟨0, Nat.pos_of_ne_zero h₀⟩ :: s.tail).prod = s[0] * s.tail.prod := by 
    simp
  rwa [EqCons_Tail.of.NeLength_0 h₀] at h_prod


-- created on 2024-07-01
-- updated on 2026-12-20
