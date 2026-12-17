module
public import Initialize.Tactic.Attr.Basic
public import Lemma.Nat.Le.of.Prod.eq.IteGt
public import Lemma.Nat.Lt.is.Le.Ne
public import Lemma.Nat.Eq.Eq.UFn
open Bool Nat


@[path]
private lemma main
  [LinearOrder α]
  {a b a' b' : α}
-- given
  (h₀ : a ≠ b)
  (h₁ : (⟨a', b'⟩ : α × α) = if a > b then
    ⟨b, a⟩
  else
    ⟨a, b⟩) :
-- imply
  a' < b' := by
-- proof
  have := Le.of.Prod.eq.IteGt h₁
  apply Lt.of.Le.Ne this
  by_contra h
  split at h₁ <;>
  ·
    rw [h] at h₁
    have h_1 := Eq.Eq.UFn h₁ Prod.fst
    simp at h_1
    have h_2 := Eq.Eq.UFn h₁ Prod.snd
    simp at h_2
    simp_all [h₀]


-- created on 2025-06-20
-- updated on 2026-12-15
