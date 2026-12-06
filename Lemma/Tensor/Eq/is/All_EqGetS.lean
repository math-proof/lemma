import Lemma.Tensor.Eq.of.All_EqDataSGetToVector
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.Eq.is.All_EqGetS)
- [comm](?lemma=Tensor.All_EqGetS.is.Eq)
- [mp](?lemma=Tensor.All_EqGetS.of.Eq)
- [mpr](?lemma=Tensor.Eq.of.All_EqGetS)
- [fin](?lemma=Tensor.Eq.is.All_EqGetS.fin)
- [fin.comm](?lemma=Tensor.All_EqGetS.is.Eq.fin)
- [fin.mp](?lemma=Tensor.All_EqGetS.of.Eq.fin)
- [fin.mpr](?lemma=Tensor.Eq.of.All_EqGetS.fin)
-/
@[path, comm, mp, mpr, fin, fin.comm, fin.mp, fin.mpr]
private lemma main
-- given
  (A B : Tensor α (m :: s)) :
-- imply
  A = B ↔ ∀ i : Fin m, A[i] = B[i] := by
-- proof
  constructor <;>
    intro h
  ·
    aesop
  ·
    simp [Eq.is.EqDataS (s := s)] at h
    simp [GetElem.getElem] at h
    simp [Tensor.get] at h
    have h_all : ∀ i : Fin m, A.toVector[i].data = B.toVector[i].data := by
      intro i
      have h_eq := h i
      have hi : i < A.length := by
        simp [Tensor.length]
      have hi : i < B.length := by
        simp [Tensor.length]
      assumption
    apply Eq.of.All_EqDataSGetToVector h_all


-- created on 2025-05-06
-- updated on 2025-05-18
