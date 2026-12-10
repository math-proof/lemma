module
public import Lemma.Nat.Add
open Nat


@[path, comm, mp, mpr]
private lemma right
  {a b : ℕ}
-- given
  (h : a ≥ b)
  (c : ℕ) :
-- imply
  a - b < c ↔ a < c + b :=
-- proof
  Nat.sub_lt_iff_lt_add h

/--
attribute generated:
- [path](?lemma=Nat.LtSub.is.Lt_Add.of.Ge)
- [comm](?lemma=Nat.Lt_Add.is.LtSub.of.Ge)
- [mp](?lemma=Nat.Lt_Add.of.LtSub.Ge)
- [mpr](?lemma=Nat.LtSub.of.Lt_Add.Ge)
-/
@[path, comm, mp, mpr]
private lemma main
  {a b : ℕ}
-- given
  (h : a ≥ b)
  (c : ℕ) :
-- imply
  a - b < c ↔ a < b + c := by
-- proof
  rw [right h]
  rw [Add.comm]


-- created on 2025-08-02
-- updated on 2026-12-10
