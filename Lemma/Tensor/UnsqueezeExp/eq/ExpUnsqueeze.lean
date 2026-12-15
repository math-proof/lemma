import Lemma.Bool.SEq.is.EqCast.of.Eq
import Lemma.Tensor.DataExp.eq.ExpData
import Lemma.Tensor.DataUnsqueeze.as.Data
import Lemma.Vector.SEqExpS.of.SEq
open Bool Exp List Tensor Vector Fin


@[path]
private lemma main
  [Exp α]
-- given
  (X : Tensor α s)
  (d : ℕ) :
-- imply
  (exp X).unsqueeze d = exp (X.unsqueeze d) := by
-- proof
  apply Eq.of.EqDataS
  rw [DataExp.eq.ExpData]
  have h_s := ProdInsertIdx.eq.Prod s d
  symm at h_s
  simp [DataUnsqueeze.eq.Cast_Data]
  apply EqCast.of.SEq.Eq h_s
  apply SEqExpS.of.SEq
  apply SEq_Cast.of.Eq h_s

@[path]
private lemma ndarray
  [Exp α]
-- given
  (X : NDArray α s)
  (d : ℕ) :
-- imply
  (exp X).unsqueeze d = exp (X.unsqueeze d) := by
-- proof
  apply congrArg NDArray.mk
  funext i
  simp only [NDArray.unsqueeze, NDArray.reshape]
  split
  next h0 =>
    exact Fin.elim0 (Fin.cast (zero_dvd_iff.mp (h0 ▸ (by rw [ProdInsertIdx.eq.Prod]))) i)
  next h0 =>
    rfl


-- created on 2025-12-04
-- updated on 2026-12-15
