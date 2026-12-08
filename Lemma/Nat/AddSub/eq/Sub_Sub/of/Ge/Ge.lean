module
public import Initialize.Tactic.Attr.Basic
public import Theorem.Nat.EqSubAdd
public import Lemma.Nat.Sub_Add.eq.SubSub
public import Lemma.Nat.EqAddSub.of.Ge
public import Lemma.Nat.Le_Sub.of.LeAdd
public import Lemma.Nat.GeSub.of.Ge_Add.left
open Nat


/--
attribute generated:
- [path](?lemma=Nat.AddSub.eq.Sub_Sub.of.Ge.Ge)
- [comm](?lemma=Nat.Sub_Sub.eq.AddSub.of.Ge.Ge)
-/
@[path, comm]
private lemma main
  {a b c : ℕ}
-- given
  (h₀ : a ≥ b)
  (h₁ : b ≥ c) :
-- imply
  a - b + c = a - (b - c) := by
-- proof
  let d := b - c
  have h_b : b = d + c := by
    simp [d, h₁]
  rw [h_b] at h₀ ⊢
  rw [EqSubAdd]
  rw [Sub_Add.eq.SubSub]
  rw [EqAddSub.of.Ge]
  apply GeSub.of.Ge_Add.left h₀


-- created on 2025-06-18
-- updated on 2026-12-08
