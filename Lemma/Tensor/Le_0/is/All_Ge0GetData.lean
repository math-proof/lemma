import Lemma.Vector.Le.is.All_Le
import Instance.Data.Tensor.Tensor
open Tensor Vector


/--
attribute generated:
- [path](?lemma=Tensor.Le_0.is.All_Ge0GetData)
- [comm](?lemma=Tensor.All_Ge0GetData.is.Le_0)
- [mp](?lemma=Tensor.All_Ge0GetData.of.Le_0)
- [mpr](?lemma=Tensor.Le_0.of.All_Ge0GetData)
-/
@[path, comm, mp, mpr]
private lemma main
  [LE α] [Zero α]
  {A : Tensor α s} :
-- imply
  A ≤ 0 ↔ ∀ k : Fin s.prod, A.data[k] ≤ 0 := by
-- proof
  constructor
  ·
    intro h k
    have h' := h k
    dsimp [LE.le, GetElem.getElem] at h'
    rw [EqData0'0] at h'
    rwa [EqGet0_0.fin] at h'
  ·
    intro h
    dsimp [LE.le]
    rw [EqData0'0]
    apply Vector.Le.of.All_Le
    intro i
    have hi := h i
    dsimp [GetElem.getElem] at hi ⊢
    rwa [EqGet0_0.fin (α := α)]

@[path, comm, mp, mpr]
private lemma ndarray
  [LE α] [Zero α]
  {A : NDArray α s} :
-- imply
  A ≤ 0 ↔ ∀ k : Fin s.prod, A.data k ≤ 0 := by
-- proof
  rfl


-- created on 2026-07-27
-- updated on 2026-12-09
