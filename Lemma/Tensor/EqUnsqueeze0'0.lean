import Lemma.Tensor.Eq.is.EqDataS
import Lemma.Tensor.EqData0'0
import Lemma.Tensor.Unsqueeze.eq.TensorCast_Data
import Lemma.Vector.EqCast_0'0.of.Eq
open List Tensor Vector


@[path]
private lemma main
  [Zero α]
-- given
  (s : List ℕ)
  (d : ℕ) :
-- imply
  (0 : Tensor α s).unsqueeze d = 0 := by
-- proof
  rw [Unsqueeze.eq.TensorCast_Data]
  apply Eq.of.EqDataS
  simp [EqData0'0]
  apply EqCast_0'0.of.Eq
  rw [ProdInsertIdx.eq.Prod]

@[path]
private lemma ndarray
  [Zero α]
-- given
  (s : List ℕ)
  (d : ℕ) :
-- imply
  (0 : NDArray α s).unsqueeze d = 0 := by
-- proof
  apply congrArg NDArray.mk
  funext i
  if h0 : s.prod = 0 then
    exact Fin.elim0 (Fin.cast (by rwa [ProdInsertIdx.eq.Prod]) i)
  else
    rw [dite_eq_right h0]
    rfl


-- created on 2026-07-14
-- updated on 2026-12-13
