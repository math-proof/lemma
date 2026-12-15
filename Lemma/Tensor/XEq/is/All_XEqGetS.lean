import Lemma.Tensor.DataGet.eq.GetUnflattenData
import Lemma.Tensor.XEq.is.XEqDataS
import Lemma.Vector.XEq.is.All_XEqGetS
open Fin Nat Tensor Vector


/--
attribute generated:
- [path](?lemma=Tensor.XEq.is.All_XEqGetS)
- [comm](?lemma=Tensor.All_XEqGetS.is.XEq)
- [mp](?lemma=Tensor.All_XEqGetS.of.XEq)
- [mpr](?lemma=Tensor.XEq.of.All_XEqGetS)
- [fin](?lemma=Tensor.XEq.is.All_XEqGetS.fin)
- [fin.comm](?lemma=Tensor.All_XEqGetS.is.XEq.fin)
- [fin.mp](?lemma=Tensor.All_XEqGetS.of.XEq.fin)
- [fin.mpr](?lemma=Tensor.XEq.of.All_XEqGetS.fin)
-/
@[path, comm, mp, mpr, fin, fin.comm, fin.mp, fin.mpr]
private lemma main
  [XEq α]
-- given
  (A B : Tensor α (m :: s)) :
-- imply
  A ≈ B ↔ ∀ i : Fin m, A[i] ≈ B[i] := by
-- proof
  rw [XEq.is.XEqDataS]
  rw [Vector.XEq.is.All_XEqGetS.fin]
  constructor
  ·
    intro h i
    rw [XEq.is.XEqDataS]
    simp [GetElem.getElem]
    erw [DataGet.eq.GetUnflattenData.fin]
    erw [DataGet.eq.GetUnflattenData.fin]
    apply Vector.XEq.of.All_XEqGetS.fin
    intro j
    erw [GetUnflatten.eq.Get_AddMul.fin]
    erw [GetUnflatten.eq.Get_AddMul.fin]
    apply h ⟨i * s.prod + j, by simp; apply AddMul.lt.Mul⟩
  ·
    intro h k
    have h_k := k.isLt
    simp at h_k
    let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.of.Lt_Mul h_k
    have h_qr := Eq_Fin.of.EqVal h_qr
    simp [h_qr]
    have h := h q
    rw [XEq.is.XEqDataS] at h
    simp [GetElem.getElem] at h
    erw [DataGet.eq.GetUnflattenData.fin] at h
    erw [DataGet.eq.GetUnflattenData.fin] at h
    have h := Vector.All_XEqGetS.of.XEq.fin h r
    erw [GetUnflatten.eq.Get_AddMul.fin] at h
    erw [GetUnflatten.eq.Get_AddMul.fin] at h
    assumption

@[path, comm, mp, mpr]
private lemma ndarray
  [XEq α]
-- given
  (A B : NDArray α (m :: s)) :
-- imply
  A ≈ B ↔ ∀ i : Fin m, A[i] ≈ B[i] := by
-- proof
  rw [XEq.is.XEqDataS.ndarray]
  change (∀ k, A.data k ≈ B.data k) ↔ ∀ i, A[i] ≈ B[i]
  constructor
  ·
    intro h i
    rw [XEq.is.XEqDataS.ndarray]
    rw [DataGet.eq.GetUnflattenData.ndarray]
    rw [DataGet.eq.GetUnflattenData.ndarray]
    intro j
    exact h (finProdFinEquiv (i, j))
  ·
    intro h k
    have h_k := k.isLt
    simp at h_k
    let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.of.Lt_Mul h_k
    have h_qr := Eq_Fin.of.EqVal h_qr
    simp [h_qr]
    have h := h q
    rw [XEq.is.XEqDataS.ndarray] at h
    rw [DataGet.eq.GetUnflattenData.ndarray] at h
    rw [DataGet.eq.GetUnflattenData.ndarray] at h
    have h := h r
    change A.data (finProdFinEquiv (q, r)) ≈ B.data (finProdFinEquiv (q, r)) at h
    have he : (⟨q * s.prod + r, AddMul.lt.Mul q r⟩ : Fin (m :: s).prod) =
        finProdFinEquiv (q, r) := by
      apply Fin.ext
      change q.val * s.prod + r.val = r.val + s.prod * q.val
      rw [Nat.mul_comm s.prod q.val]
      exact Nat.add_comm (q.val * s.prod) r.val
    convert h using 1
    · exact congrArg A.data he
    · exact congrArg B.data he


-- created on 2025-12-24
-- updated on 2026-12-15
