import Instance.Data.Tensor.Tensor
import Lemma.Nat.Lt_Add
import Lemma.Vector.GetCast_Map.eq.UFnGet.of.Eq.Lt
import Lemma.Vector.GetUnflatten.of.Eq.Lt.Eq.Eq
import Lemma.Vector.GetUnflatten.as.ArraySliceAppend
import Lemma.Vector.SEqArraySliceS.of.Eq
import Lemma.List.Prod.eq.Foldr
open Vector List Bool Nat


/--
attribute generated:
- [path](?lemma=Tensor.GetAppend.eq.Get)
- [fin](?lemma=Tensor.GetAppend.eq.Get.fin)
-/
@[path, fin]
private lemma main
-- given
  (A : Tensor α (m :: s))
  (B : Tensor α (n :: s))
  (i : Fin m) :
-- imply
  have : i < m + n := by linarith [i.isLt]
  (Tensor.vstack A B)[i] = A[i] := by
-- proof
  simp [GetElem.getElem]
  simp [Tensor.get]
  have h_lt := Lt_Add i n
  have hi := i.isLt
  simp [Tensor.length]
  simp [Tensor.vstack, HAppend.hAppend]
  simp [Tensor.toVector]
  repeat erw [GetCast_Map.eq.UFnGet.of.Eq.Lt (by simp_all) (by simp)]
  unfold List.Vector.splitAt
  simp
  apply Eq.of.SEq
  apply SEq.of.SEq.SEq (c := A.data.unflatten[i])
  ·
    apply SEq.of.SEq.SEq (c := (A.data ++ B.data).array_slice (i * s.prod) s.prod)
    ·
      rw [GetUnflatten.eq.Cast_ArraySlice.of.Lt (by linarith)]
      apply SEqCast.of.SEq.Eq
      ·
        simp_all
      ·
        apply SEqCast.of.SEq.Eq (by simp_all [Le_SubMulS.of.Lt h_lt])
        apply SEqArraySliceS.of.Eq
        apply SEqCast.of.SEq.Eq
        simp
        apply SEqCast.of.SEq.Eq
        simp [Nat.add_mul]
        rfl
    ·
      apply GetUnflatten.as.ArraySliceAppend
  ·
    apply GetUnflatten.of.Eq.Lt.Eq.Eq
    ·
      simp
    ·
      aesop
    ·
      apply SEqCast.of.Eq
      simp [Foldr.eq.Prod]

@[path]
private lemma ndarray
-- given
  (A : NDArray α (m :: s))
  (B : NDArray α (n :: s))
  (i : Fin m) :
-- imply
  have : i < m + n := by linarith [i.isLt]
  (NDArray.vstack A B)[i] = A[i] := by
-- proof
  have cast_fin_apply : ∀ {a b : ℕ} (h : a = b) (f : Fin a → α) (i : Fin b),
      cast (congrArg (fun k => Fin k → α) h) f i = f[Fin.cast h.symm i] := by
    intro a b h f i
    subst b
    rfl
  apply congrArg NDArray.mk
  funext k
  have hlt_m : i.val * s.prod + k.val < m * s.prod := calc
    _ < i.val * s.prod + s.prod := Nat.add_lt_add_left k.isLt _
    _ = (i.val + 1) * s.prod := (Nat.succ_mul _ _).symm
    _ ≤ m * s.prod := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt i.isLt)
  have hlt : i.val * s.prod + k.val < (m :: s).prod := by
    simpa [List.prod_cons] using hlt_m
  have hlt' : i.val * s.prod + k.val < ((m + n) :: s).prod := by
    have hmn : m * s.prod ≤ (m + n) * s.prod :=
      Nat.mul_le_mul_right _ (Nat.le_add_right m n)
    simp only [List.prod_cons]
    exact lt_of_lt_of_le hlt_m hmn
  have hprod : ((m + n) :: s).prod = (m :: s).prod + (n :: s).prod := by
    simp [List.prod_cons, Nat.add_mul]
  change cast (congrArg (fun l => Fin l → α) hprod.symm) (Fin.append A.data B.data)
      ⟨i.val * s.prod + k.val, hlt'⟩ =
    A.data ⟨i.val * s.prod + k.val, hlt⟩
  rw [cast_fin_apply]
  have hidx : Fin.cast hprod ⟨i.val * s.prod + k.val, hlt'⟩ =
      Fin.castAdd (n :: s).prod ⟨i.val * s.prod + k.val, hlt⟩ := by
    apply Fin.ext
    rfl
  calc
    _ = (Fin.append A.data B.data)[Fin.castAdd (n :: s).prod
        ⟨i.val * s.prod + k.val, hlt⟩] := by
      simp only [hidx]
    _ = A.data ⟨i.val * s.prod + k.val, hlt⟩ :=
      Fin.append_left A.data B.data ⟨i.val * s.prod + k.val, hlt⟩
  exact hprod.symm


-- created on 2025-05-31
-- updated on 2026-12-07
