module
public import Lemma.Nat.Min.eq.IteLe
public import Lemma.Nat.Ite.eq.SubIte
public import Lemma.Nat.LeSubS.is.Le.of.Le
public import Lemma.Nat.NotLe.is.Gt
public import Lemma.Nat.Sub.eq.Zero.of.Lt
public import Lemma.Nat.Gt_Min.of.Gt
public import Lemma.Nat.Min
open Nat


/--
attribute generated:
- [path](?lemma=Nat.SubMin.eq.MinSubS)
- [comm](?lemma=Nat.MinSubS.eq.SubMin)
-/
@[path, comm]
private lemma main
-- given
  (a b d : ℕ) :
-- imply
  a ⊓ b - d = (a - d) ⊓ (b - d) := by
-- proof
  if h : d ≤ b then
    repeat rw [Min.eq.IteLe]
    rw [SubIte.eq.Ite]
    simp [LeSubS.is.Le.of.Le h]
  else
    have h := Gt.of.NotLe h
    have h_eq := Sub.eq.Zero.of.Lt h
    rw [h_eq]
    simp
    have h := Gt_Min.of.Gt h a
    rw [Min.comm] at h
    have h := Sub.eq.Zero.of.Lt h
    rw [h]


-- created on 2025-10-16
-- updated on 2026-12-07
