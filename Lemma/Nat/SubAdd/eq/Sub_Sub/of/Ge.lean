module
public import Lemma.Nat.EqSubAdd
public import Lemma.Nat.Sub_Add.eq.SubSub
public import Instance.Data.Int.Integers
open Nat


/--
attribute generated:
- [path](?lemma=Nat.SubAdd.eq.Sub_Sub.of.Ge)
- [comm](?lemma=Nat.Sub_Sub.eq.SubAdd.of.Ge)
-/
@[path, comm]
private lemma main
  {b c : ℕ}
-- given
  (h : b ≥ c)
  (a : ℕ) :
-- imply
  a + c - b = a - (b - c) := by
-- proof
  let d := b - c
  have h_b : b = d + c := by
    simp [d, h]
  rw [h_b]
  rw [EqSubAdd]
  rw [_root_.add_comm d c]
  rw [Sub_Add.eq.SubSub]
  rw [EqSubAdd]


-- created on 2025-06-20
-- updated on 2026-12-10
