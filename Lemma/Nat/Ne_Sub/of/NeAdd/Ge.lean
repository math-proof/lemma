module
public import Lemma.Nat.EqAdd_Sub.of.Ge
open Nat


@[path, comm 2]
private lemma left
  {x a b : ℕ}
-- given
  (h₀ : a ≥ b)
  (h₁ : b + x ≠ a) :
-- imply
  x ≠ a - b := by
-- proof
  by_contra h'
  rw [h'] at h₁
  rw [EqAdd_Sub.of.Ge h₀] at h₁
  contradiction

/--
attribute generated:
- [path](?lemma=Nat.Ne_Sub.of.NeAdd.Ge)
- [comm 2](?lemma=Nat.NeSub.of.Ne_Add.Ge)
-/
@[path, comm 2]
private lemma main
  {x a b : ℕ}
-- given
  (h₀ : a ≥ b)
  (h₁ : x + b ≠ a) :
-- imply
  x ≠ a - b := by
-- proof
  by_contra h'
  rw [h'] at h₁
  rw [EqAddSub.of.Ge h₀] at h₁
  contradiction


-- created on 2025-06-11
-- updated on 2026-12-10
