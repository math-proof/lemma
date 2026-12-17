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
    apply Eq.of.All_EqDataSGetToVector
    intro i
    have h_eq := h i
    have hi : i < A.length := by
      simp [Tensor.length]
    have hi : i < B.length := by
      simp [Tensor.length]
    assumption

@[path, comm, mp, mpr]
private lemma ndarray
-- given
  (A B : NDArray α (m :: s)) :
-- imply
  A = B ↔ ∀ i : Fin m, A[i] = B[i] := by
-- proof
  constructor
  ·
    intro h
    subst h
    intro i
    rfl
  ·
    intro h
    apply Eq.of.All_EqDataSGetToVector.ndarray
    intro i
    have hA : A.toVector i = A[i] := rfl
    have hB : B.toVector i = B[i] := rfl
    rw [hA, hB]
    exact congrArg NDArray.data (h i)


-- created on 2025-05-06
-- updated on 2026-12-15
