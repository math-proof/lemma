import Lemma.Nat.Eq.of.Le.Le
import Lemma.Nat.Ge.of.Eq
import Lemma.Set.Le.of.In_Icc
open Nat Set


/--
attribute generated:
- [path](?lemma=Nat.Eq.is.Ge.of.In_Icc)
- [comm](?lemma=Nat.Eq.is.Ge.of.In_Icc)
- [mp](?lemma=Nat.Eq.is.Ge.of.In_Icc)
- [mpr](?lemma=Nat.Eq.is.Ge.of.In_Icc)
-/
@[path, comm, mp, mpr]
private lemma main
  [PartialOrder α]
  {a b : α}
-- given
  (h₁ : x ∈ Icc a b) :
-- imply
  x = b ↔ x ≥ b := by
-- proof
  constructor
  ·
    apply Ge.of.Eq
  ·
    intro h₀
    apply Eq.of.Le.Le (Le.of.In_Icc h₁) h₀


-- created on 2019-06-04
-- updated on 2026-08-28
