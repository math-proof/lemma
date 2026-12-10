import Lemma.Tensor.Length.eq.Get_0.of.GtLength_0
import Def.Data.Tensor.Unsqueeze
import Lemma.List.LengthInsertIdx.eq.Add1Length.of.GeLength
import Lemma.List.LengthInsertIdx.eq.Length.of.LtLength
import Lemma.List.InsertIdxCons.eq.Cons_InsertIdx.of.Gt_0
open Tensor List Bool Nat


@[path]
private lemma main
-- given
  (h : d > 0)
  (X : Tensor α s) :
-- imply
  (X.unsqueeze d).length = X.length := by
-- proof
  match s with
  | [] =>
    simp [Tensor.length]
    match h_insert : [].insertIdx d 1, h_d : X.unsqueeze d with
    | [], t =>
      simp
    | _ :: tail, t =>
      simp
      have := UFn.of.Eq h_insert List.length
      simp at this
      rw [LengthInsertIdx.eq.Length.of.LtLength] at this
      ·
        simp at this
      ·
        simp
        linarith
  | s₀ :: s =>
    rw [Length.eq.Get_0.of.GtLength_0]
    ·
      rw [Length.eq.Get_0.of.GtLength_0 (by simp)]
      simp_all [InsertIdxCons.eq.Cons_InsertIdx.of.Gt_0]
    ·
      if h : d ≤ (s₀ :: s).length then
        rw [LengthInsertIdx.eq.Add1Length.of.GeLength (by simpa)]
        simp
      else
        simp at h
        rw [LengthInsertIdx.eq.Length.of.LtLength (by assumption)]
        simp

@[path]
private lemma ndarray
-- given
  (h : d > 0)
  (X : NDArray α s) :
-- imply
  (X.unsqueeze d).length = X.length := by
-- proof
  cases d with
  | zero => exact False.elim (Nat.lt_irrefl 0 h)
  | succ d =>
    cases s with
    | nil => simp [NDArray.length]
    | cons s₀ s =>
      simp [NDArray.length]


-- created on 2025-07-12
-- updated on 2026-12-10
