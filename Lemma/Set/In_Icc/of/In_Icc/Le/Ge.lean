import Lemma.Nat.Lt.of.Lt.Le
import Lemma.Set.In_Icc.is.Le.et.Le
open Nat Set


@[path]
private lemma main
  [Preorder α]
  {a b a' b' x : α}
-- given
  (h₀ : a' ≤ a)
  (h₁ : b' ≥ b)
  (h : x ∈ Icc a b) :
-- imply
  x ∈ Icc a' b' := by
-- proof
  apply In_Icc.of.Le.et.Le
  ·
    exact le_trans h₀ (Le.et.Le.of.In_Icc h).1
  ·
    exact le_trans (Le.et.Le.of.In_Icc h).2 h₁


-- created on 2026-08-20
-- updated on 2026-12-30
