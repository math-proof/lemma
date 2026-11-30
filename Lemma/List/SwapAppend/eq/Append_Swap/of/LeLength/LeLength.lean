module
public import Initialize.Tactic.Attr.Basic
public import Def.Data.List.List.Basic
public import Theorem.List.SwapAppend.eq.Append_Swap
public import Lemma.Nat.EqAdd_Sub.of.Ge
open List Nat
public section


@[path]
private lemma main
  {a : List α}
  {i j : ℕ}
-- given
  (h₀ : a.length ≤ i)
  (h₁ : a.length ≤ j)
  (b : List α) :
-- imply
  (a ++ b).swap i j = a ++ b.swap (i - a.length) (j - a.length) := by
-- proof
  have := SwapAppend.eq.Append_Swap a b (i - a.length) (j - a.length)
  rw [EqAdd_Sub.of.Ge h₀] at this
  rwa [EqAdd_Sub.of.Ge h₁] at this


-- created on 2025-06-10
-- updated on 2026-11-29
