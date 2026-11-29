import Instance.Data.Tensor.Tensor
open Tensor Vector


/--
attribute generated:
- [path](?lemma=Tensor.Ge0Mul.is.Ge0MulDataS)
- [comm](?lemma=Tensor.Ge0Mul.is.Ge0MulDataS)
- [mp](?lemma=Tensor.Ge0Mul.is.Ge0MulDataS)
- [mpr](?lemma=Tensor.Ge0Mul.is.Ge0MulDataS)
-/
@[path, comm, mp, mpr]
private lemma main
  [LE α] [Zero α] [Mul α]
  {A B : Tensor α s} :
-- imply
  A * B ≤ 0 ↔ A.data * B.data ≤ 0 := by
-- proof
  constructor
  · intro h i
    have hi := h i
    dsimp [GetElem.getElem] at hi ⊢
    rw [DataMul.eq.MulDataS] at hi
    exact hi
  · intro h i
    have hi := h i
    dsimp [GetElem.getElem] at hi ⊢
    conv_lhs => rw [DataMul.eq.MulDataS]
    rw [EqData0'0, EqGet0_0.fin]
    rwa [EqGet0_0.fin] at hi


-- created on 2026-08-08
