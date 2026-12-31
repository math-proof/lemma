import Instance.Data.Vector.Vector
import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.TypeStar
import Theorem.GetElem.EqGet.Lt.Nat.FunctionFin
import Theorem.GetElem.EqGet.Fin.FunctionFin
import Lemma.List.LengthSlice.eq.Min
import Lemma.Nat.EqGetSlicedIndices.Lt_Stop.LeStop.GtStop0
open List Nat


/--
attribute generated:
- [path](?lemma=Vector.EqGetIndices.of.Lt_Min)
- [fin](?lemma=Vector.EqGetIndices.of.Lt_Min)
-/
@[path, fin]
private lemma main
  {i n m : ℕ}
-- given
  (h : i < n ⊓ m) :
-- imply
  (List.Vector.indices ⟨0, n, 1⟩ m)[i]'(by simp_all [LengthSlice.eq.Min]) = i := by
-- proof
  unfold List.Vector.indices
  simp [GetElem.getElem]
  simp [List.Vector.get]
  simp [Slice.range]
  split_ifs with h
  ·
    simp [EqAdd_Mul_DivSub1Sign_2] at h
    simp [EqAdd_Mul_DivSub1Sign_2.zero] at h
    omega
  ·
    apply EqGetSlicedIndices.Lt_Stop.LeStop.GtStop0
    simp_all [EqAdd_Mul_DivSub1Sign_2]

@[path, Fun]
private lemma Fun
  {i n m : ℕ}
-- given
  (h : i < n ⊓ m) :
-- imply
  (Slice.indices ⟨0, n, 1⟩ m)[i]'(by simp_all [LengthSlice.eq.Min]) = i := by
-- proof
  unfold Slice.indices List.Vector.indices
  simp [GetElem.getElem]
  simp [List.Vector.get]
  simp [Slice.range]
  split_ifs with h
  ·
    simp [EqAdd_Mul_DivSub1Sign_2] at h
    simp [EqAdd_Mul_DivSub1Sign_2.zero] at h
    omega
  ·
    apply EqGetSlicedIndices.Lt_Stop.LeStop.GtStop0
    simp_all [EqAdd_Mul_DivSub1Sign_2]


-- created on 2025-08-04
-- updated on 2026-11-29
