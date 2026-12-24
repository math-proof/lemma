import Lemma.Tensor.Eq.is.All_EqGetS
import Lemma.Tensor.GetSum.as.SumGet.of.GtGet_0.LtAdd_1Length
open Bool Tensor
set_option maxHeartbeats 200000


@[path]
private lemma main
  [Add α] [Zero α]
-- given
  (h : s.length > d)
  (f : Fin n → Tensor α s):
-- imply
  ([k < n] f[k]).sum (d + 1) = [k < n] f[k].sum d := by
-- proof
  apply Eq.of.All_EqGetS
  intro i
  conv_rhs => rw [EqGetStack (fun j : Fin n => f[j].sum d) i]
  apply Eq.of.SEq
  have := GetSum.as.SumGet.of.GtGet_0.LtAdd_1Length (i := i) (d := d) (by simpa using Nat.succ_lt_succ h) (by simp) ([k < n] f[k])
  apply this.trans
  simp [GetElem.getElem]
  erw [EqGetStack.fin]

@[path]
private lemma ndarray
  [Add α] [Zero α]
-- given
  (h : s.length > d)
  (f : Fin n → NDArray α s):
-- imply
  ([k : n] f[k]).sum (d + 1) = [k : n] f[k].sum d := by
-- proof
  apply Eq.of.All_EqGetS.ndarray
  intro i
  conv_rhs => erw [EqGetStack.ndarray (fun j : Fin n => f[j].sum d) i]
  apply Eq.of.SEq
  have := GetSum.as.SumGet.of.GtGet_0.LtAdd_1Length.ndarray (i := i) (d := d) (by simpa using Nat.succ_lt_succ h) (by simp) ([k : n] f[k])
  apply this.trans
  simp [GetElem.getElem]
  have h_get : (([k : n] f[k]).get ⟨↑i, by simp [NDArray.length]⟩) = f[i] := by
    change ([k : n] f[k])[i] = f[i]
    exact EqGetStack.ndarray (fun j : Fin n => f[j]) i
  erw [h_get]
  rfl


-- created on 2025-11-15
-- updated on 2026-12-24
