import Lemma.Tensor.Slice.of.Eq
import Lemma.Tensor.Get.of.Eq.Lt
open Tensor List Nat


/--
attribute generated:
- [path](?lemma=Tensor.Eq.is.GetSlice.Get)
- [comm](?lemma=Tensor.GetSlice.Get.is.Eq)
- [mp](?lemma=Tensor.GetSlice.Get.of.Eq)
- [mpr](?lemma=Tensor.Eq.of.GetSlice.Get)
-/
@[path, comm, mp, mpr]
private lemma main
  {n : ℕ}
  {X Y : Tensor α ((n + 1) :: s)} :
-- imply
  X = Y ↔ X[:n] = Y[:n] ∧ X[n]'(by simp [Tensor.length]) = Y[n]'(by simp [Tensor.length]) := by
-- proof
  constructor
  ·
    intro h
    constructor
    ·
      apply Slice.of.Eq h
    ·
      exact Get.of.Eq.Lt (by simp) h
  ·
    intro ⟨h_slice, h_n⟩
    apply Eq.of.All_EqGetS
    intro i
    have hi : (i : ℕ) < n + 1 := by
      simpa [Tensor.length] using i.isLt
    if hlt : (i : ℕ) < n then
      have h_bound := Lt_Min.of.Lt.Lt hlt hi
      have hi_slice : (i : ℕ) < X[:n].length := by
        simp [LengthSlice.eq.Min, Tensor.length]
        exact hlt
      have hx := GetGetSlice.eq.Get.of.Lt_Min X h_bound
      have hy := GetGetSlice.eq.Get.of.Lt_Min Y h_bound
      have h_gets := All_EqGetS.of.Eq h_slice ⟨i, hi_slice⟩
      simp only [GetElem.getElem] at hx hy h_gets ⊢
      apply Eq.trans hx.symm
      apply Eq.trans _ hy
      convert h_gets
      exact Iff.rfl
    else
      have hineq : (i : ℕ) = n := Nat.eq_of_lt_succ_of_not_lt hi hlt
      simp only [GetElem.getElem] at h_n ⊢
      convert h_n
      ·
        apply Fin.eq_of_val_eq
        exact hineq
      ·
        apply Fin.eq_of_val_eq
        exact hineq

@[path, comm, mp, mpr]
private lemma ndarray
  {n : ℕ}
  {X Y : NDArray α ((n + 1) :: s)} :
-- imply
  X = Y ↔ X[:n] = Y[:n] ∧ X[n]'(by simp [NDArray.length]) = Y[n]'(by simp [NDArray.length]) := by
-- proof
  constructor
  ·
    intro h
    subst h
    constructor <;> rfl
  ·
    intro ⟨h_slice, h_n⟩
    apply Eq.of.All_EqGetS.ndarray
    intro i
    have hi : (i : ℕ) < n + 1 := by
      simpa [NDArray.length] using i.isLt
    if hlt : (i : ℕ) < n then
      have h_bound := Lt_Min.of.Lt.Lt hlt hi
      have hi_slice : (i : ℕ) < X[:n].length := by
        simp [NDArray.length, LengthSlice.eq.Min]
        exact hlt
      have hx := GetGetSlice.eq.Get.of.Lt_Min.ndarray X h_bound
      have hy := GetGetSlice.eq.Get.of.Lt_Min.ndarray Y h_bound
      have h_gets := All_EqGetS.of.Eq.ndarray h_slice ⟨i, hi_slice⟩
      simp only [GetElem.getElem] at hx hy h_gets ⊢
      apply Eq.trans hx.symm
      apply Eq.trans _ hy
      convert h_gets
      exact Iff.rfl
    else
      have hineq : (i : ℕ) = n := Nat.eq_of_lt_succ_of_not_lt hi hlt
      simp only [GetElem.getElem] at h_n ⊢
      convert h_n
      ·
        apply Fin.eq_of_val_eq
        exact hineq
      ·
        apply Fin.eq_of_val_eq
        exact hineq


-- created on 2023-03-22
-- updated on 2026-12-20
