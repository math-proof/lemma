import Theorem.Logic.SEq
import Lemma.Vector.Eq.of.Val
open Vector Bool


@[path]
private lemma main
  {a : List.Vector α n}
  {b : List.Vector α m}
-- given
  (h : a.val = b.val) :
-- imply
  a ≃ b := by
-- proof
  have h_length := UFn.of.Eq h List.length
  simp at h_length
  constructor
  .
    assumption
  .
    subst h_length
    simp
    apply Eq.of.Val h

@[path]
private lemma Fun
  {a : Fin n → α}
  {b : Fin m → α}
-- given
  (h : List.ofFn a = List.ofFn b) :
-- imply
  @SEq ℕ (fun k => Fin k → α) n m a b := by
-- proof
  have hn : n = m := by
    simpa [List.length_ofFn] using congrArg List.length h
  subst hn
  exact ⟨rfl, heq_of_eq (List.ofFn_injective h)⟩


-- created on 2025-07-25
-- updated on 2026-11-30
