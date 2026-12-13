import Lemma.Set.In.is.In_Inter.ou.In_SDiff
import Lemma.Bool.ToNat.Iff
import Lemma.Bool.BoolOr.eq.SubAddBoolS
import Lemma.Set.In_Inter.is.In.In
import Lemma.Set.InterInter.eq.Inter_Inter
open Set Bool


/--
attribute generated:
- [path](?lemma=Set.BoolIn.eq.AddBoolSIn)
- [comm](?lemma=Set.AddBoolSIn.eq.BoolIn)
-/
@[path, comm]
private lemma main
  [DecidableRel (· ∈ · : α → Set α → Prop)]
  {A B : Set α}
  {x : α} :
-- imply
  Bool.toNat (x ∈ A) = Bool.toNat (x ∈ A ∩ B) + Bool.toNat (x ∈ A \ B) := by
-- proof
  have := In.is.In_Inter.ou.In_SDiff (x := x) (A := A) (B := B)
  have := ToNat.Iff this
  rw [BoolOr.eq.SubAddBoolS] at this
  rw [this]
  suffices h : Bool.toNat (x ∈ A ∩ B ∧ x ∈ A \ B) = 0 by
    rw [h]
    simp
  simp only [In.In.is.In_Inter (e := x)]
  simp only [InterInter.eq.Inter_Inter]
  simp


-- created on 2025-05-01
-- updated on 2026-12-14
