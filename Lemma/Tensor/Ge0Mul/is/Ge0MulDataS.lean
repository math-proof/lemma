import Instance.Data.Tensor.Tensor
open Tensor Vector


/--
attribute generated:
- [path](?lemma=Tensor.Ge0Mul.is.Ge0MulDataS)
- [comm](?lemma=Tensor.Ge0MulDataS.is.Ge0Mul)
- [mp](?lemma=Tensor.Ge0MulDataS.of.Ge0Mul)
- [mpr](?lemma=Tensor.Ge0Mul.of.Ge0MulDataS)
-/
@[path, comm, mp, mpr]
private lemma main
  [LE α] [Zero α] [Mul α]
  {A B : Tensor α s} :
-- imply
  A * B ≤ 0 ↔ A.data * B.data ≤ 0 := by
-- proof
  constructor
  ·
    intro h i
    have hi := h i
    dsimp [GetElem.getElem] at hi ⊢
    rwa [DataMul.eq.MulDataS] at hi
  ·
    intro h i
    have hi := h i
    dsimp [GetElem.getElem] at hi ⊢
    conv_lhs => rw [DataMul.eq.MulDataS]
    rw [EqData0'0, EqGet0_0.fin]
    rwa [EqGet0_0.fin] at hi

@[path, comm, mp, mpr]
private lemma ndarray
  [LE α] [Zero α] [Mul α]
  {A B : NDArray α s} :
-- imply
  A * B ≤ 0 ↔ A.data * B.data ≤ 0 := by
-- proof
  rfl


-- created on 2026-08-08
-- updated on 2026-12-05
