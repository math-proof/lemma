module
public import Lemma.Nat.EqSubAdd
public import Lemma.Nat.MinAddS.eq.AddMin
public import Instance.Data.Int.Integers
open Nat


/--
attribute generated:
- [path](?lemma=Nat.MinSubS.eq.SubMin.of.Ge.Ge)
- [comm](?lemma=Nat.SubMin.eq.MinSubS.of.Ge.Ge)
-/
@[path, comm]
private lemma main
  {a b c : ℕ}
-- given
  (h₀ : a ≥ c)
  (h₁ : b ≥ c) :
-- imply
  (a - c) ⊓ (b - c) = a ⊓ b - c := by
-- proof
  let a' := a - c
  let b' := b - c
  have h_a : a = a' + c := by
    simp [a', h₀]
  have h_b : b = b' + c := by
    simp [b', h₁]
  rw [h_a, h_b]
  rw [MinAddS.eq.AddMin]
  repeat rw [EqSubAdd]


-- created on 2025-06-20
-- updated on 2026-12-07
