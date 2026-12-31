import Lemma.Nat.Delta.eq.Ite
open Nat

@[path]
private lemma main
  [DecidableEq α]
  {x y : α}
  {f : α → α → β}
  {g : ℕ → β}
-- given
  (h₀ : x = y)
  (h₁ : g 1 ≠ f x y) :
-- imply
  g (Bool.toNat (x = y)) ≠ f x y := by
-- proof
  rwa [Delta.eq.Ite, ite_eq_left h₀]

-- created on 2019-02-27
