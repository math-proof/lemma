import Instance.Data.Int.Integers
import Initialize.Tactic.Attr.Basic
open Nat


@[path]
private lemma main
  [IntegerRing Z]
  {x d : Z}
-- given
  (h : d ∣ x) :
-- imply
  ∃ k, x = d * k :=
-- proof
  h

@[path]
private lemma left
  [IntegerRing Z]
  {x d : Z}
-- given
  (h : d ∣ x) :
-- imply
  ∃ k, x = k * d := by
-- proof
  let ⟨k, h_eq⟩ := h
  rw [mul_comm] at h_eq
  use k


-- created on 2025-07-08
-- updated on 2026-12-04
