import Lemma.Vector.Get.of.Flatten.Lt.Lt.Eq.Eq
import Lemma.Vector.GetTranspose.eq.Get
import Lemma.Vector.GetSplitAt_1.eq.GetUnflatten
import Lemma.Vector.Get.of.SEq.Lt
open Vector Nat


@[path]
private lemma main
  {v : List.Vector α [m, n].prod}
  {v' : List.Vector α [n, m].prod}
-- given
  (h : v' ≃ (v.splitAt 1).transpose.flatten)
  (i : Fin m)
  (j : Fin n):
-- imply
  have : j * m + i < [n, m].prod := by simp [AddMul.lt.Mul j i]
  have : i * n + j < [m, n].prod := by simp [AddMul.lt.Mul i j]
  v'[j * m + i] = v[i * n + j] := by
-- proof
  rw [← EqFlattenUnflatten v'] at h
  have h_get := Get.of.Flatten.Lt.Lt.Eq.Eq
    (n := m * 1) (m := n * 1) (n' := [m].prod) (m' := n) (i := j) (j := i)
    (by simp) (by simp) (by simp) (by simp) h
  simp only [GetElem.getElem] at h_get
  erw [GetTranspose.eq.Get.fin, GetSplitAt_1.eq.GetUnflatten.fin] at h_get
  repeat erw [GetUnflatten.eq.Get_AddMul.fin] at h_get
  simp only [GetElem.getElem, show [m].prod = m by simp, show n * 1 = n by simp] at h_get ⊢
  assumption

@[path]
private lemma Fun
  {v : Fin [m, n].prod → α}
  {v' : Fin [n, m].prod → α}
-- given
  (h : SEq (Vector := fun k => Fin k → α) v'
    (Function.flatten fun j i => v.splitAt 1 i j))
  (i : Fin m)
  (j : Fin n) :
-- imply
  v' ⟨j * m + i, by simp [AddMul.lt.Mul j i]⟩ =
    v ⟨i * n + j, by simp [AddMul.lt.Mul i j]⟩ := by
-- proof
  set x : Fin [n, m].prod := ⟨j * m + i, by simp [AddMul.lt.Mul j i]⟩
  change v'[x] = v ⟨i * n + j, by simp [AddMul.lt.Mul i j]⟩
  rw [Get.of.SEq.Lt.fun (h := h) (i := x)]
  have hx : Fin.cast h.left x =
      finProdFinEquiv
        (Fin.cast (by simp) j, Fin.cast (by simp) i) := by
    apply Fin.ext
    change j.val * m + i.val = i.val + ([m, n].take 1).prod * j.val
    simp
    rw [Nat.mul_comm m j.val]
    exact Nat.add_comm (j.val * m) i.val
  simp only [hx]
  change Function.flatten (fun j i => v.splitAt 1 i j)
      (finProdFinEquiv (Fin.cast (by simp) j, Fin.cast (by simp) i)) =
    v ⟨i * n + j, by simp [AddMul.lt.Mul i j]⟩
  simp only [Function.flatten]
  rw [Equiv.symm_apply_apply]
  simp only [Function.splitAt]
  apply congrArg v
  apply Fin.ext
  simp only [Fin.val_cast]
  rw [show ([m, n].drop 1).prod = n by simp, Nat.mul_comm n i.val]
  exact Nat.add_comm j.val (i.val * n)


-- created on 2025-07-18
-- updated on 2026-12-05
