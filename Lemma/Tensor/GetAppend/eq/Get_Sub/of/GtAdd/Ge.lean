import Lemma.Vector.Unflatten.eq.AppendUnflattenS.of.SEq_Append
import Lemma.Vector.GetUnflatten.as.ArraySlice.of.Lt
import Lemma.Tensor.GetAppend.eq.AppendGetS
import Lemma.Tensor.SEqGetS.of.SEq.GtLength
import Lemma.Tensor.DataGetToVector.as.ArraySliceData
open Vector List Bool Nat Tensor


/--
attribute generated:
- [path](?lemma=Tensor.GetAppend.eq.Get_Sub.of.GtAdd.Ge)
- [fin](?lemma=Tensor.GetAppend.eq.Get_Sub.of.GtAdd.Ge.fin)
-/
@[path, fin]
private lemma main
-- given
  (h₀ : i ≥ m)
  (h₁ : m + n > i)
  (A : Tensor α (m :: s))
  (B : Tensor α (n :: s)) :
-- imply
  let h_i : i - m < n := LtSub.of.Lt_Add.Ge h₀ h₁
  (Tensor.vstack A B)[i] = B[i - m] := by
-- proof
  have h_i : i - m < n := LtSub.of.Lt_Add.Ge h₀ h₁
  let fi : Fin (m + n) := ⟨i, h₁⟩
  let fj : Fin n := ⟨i - m, h_i⟩
  simp only [GetElem.getElem, Tensor.get]
  apply Tensor.Eq.of.EqDataS
  apply Eq.of.SEq
  have hL := DataGetToVector.as.ArraySliceData (X := Tensor.vstack A B) fi
  have hR := DataGetToVector.as.ArraySliceData (X := B) fj
  let V := (Tensor.vstack A B).data
  let w := A.data ++ B.data
  have hVidx : (m :: s).prod + (n :: s).prod = ((m + n) :: s).prod := by
    simp [List.prod_cons, Nat.add_mul]
  have hVw : V ≃ w := SEqCast.of.Eq hVidx w
  have hab : (m :: s).prod + (n :: s).prod = (m + n) * s.prod := by
    simp [List.prod_cons, Nat.add_mul]
  let ab : List.Vector α ((m + n) * s.prod) := cast (congrArg (List.Vector α) hab) w
  have haw : ab ≃ w := SEqCast.of.Eq hab w
  have hVab : V ≃ ab := hVw.trans haw.symm
  have hSl : V.array_slice (i * s.prod) s.prod ≃ ab.array_slice (i * s.prod) s.prod :=
    SEqArraySliceS.of.SEq.Eq.Eq rfl rfl hVab
  have h3 : ab.unflatten[i] ≃ ab.array_slice (i * s.prod) s.prod :=
    GetUnflatten.as.ArraySlice.of.Lt h₁ ab
  have h_unf : ab.unflatten = A.data.unflatten ++ B.data.unflatten :=
    Unflatten.eq.AppendUnflattenS.of.SEq_Append haw
  have h4eq : ab.unflatten[i] = B.data.unflatten[i - m] := by
    rw [h_unf]
    exact GetAppend.eq.Get_Sub.of.Lt_Add.Ge h₀ h₁ A.data.unflatten B.data.unflatten
  refine hL.trans ((hSl.trans (h3.symm.trans ((SEq.of.Eq h4eq).trans ?_))).trans hR.symm)
  exact GetUnflatten.as.ArraySlice.of.Lt h_i B.data

@[path]
private lemma ndarray
-- given
  (h₀ : i ≥ m)
  (h₁ : m + n > i)
  (A : NDArray α (m :: s))
  (B : NDArray α (n :: s)) :
-- imply
  let h_i : i - m < n := LtSub.of.Lt_Add.Ge h₀ h₁
  (NDArray.vstack A B)[i] = B[i - m] := by
-- proof
  have h_i : i - m < n := LtSub.of.Lt_Add.Ge h₀ h₁
  have cast_fin_apply : ∀ {a b : ℕ} (h : a = b) (f : Fin a → α) (i : Fin b),
      cast (congrArg (fun k => Fin k → α) h) f i = f[Fin.cast h.symm i] := by
    intro a b h f i
    subst b
    rfl
  apply congrArg NDArray.mk
  funext k
  have hq : (i - m) * s.prod + k.val < (n :: s).prod := by
    have hlt_m : (i - m) * s.prod + k.val < n * s.prod := calc
      _ < (i - m) * s.prod + s.prod := Nat.add_lt_add_left k.isLt _
      _ = (i - m + 1) * s.prod := (Nat.succ_mul _ _).symm
      _ ≤ n * s.prod := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt h_i)
    simpa [List.prod_cons] using hlt_m
  have hlt' : i * s.prod + k.val < ((m + n) :: s).prod := by
    have hlt_m : i * s.prod + k.val < (m + n) * s.prod := calc
      _ < i * s.prod + s.prod := Nat.add_lt_add_left k.isLt _
      _ = (i + 1) * s.prod := (Nat.succ_mul _ _).symm
      _ ≤ (m + n) * s.prod := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt h₁)
    simpa [List.prod_cons] using hlt_m
  have hprod : ((m + n) :: s).prod = (m :: s).prod + (n :: s).prod := by
    simp [List.prod_cons, Nat.add_mul]
  change cast (congrArg (fun l => Fin l → α) hprod.symm) (A.data ++ B.data)
      ⟨i * s.prod + k.val, hlt'⟩ =
    B.data ⟨(i - m) * s.prod + k.val, hq⟩
  rw [cast_fin_apply hprod.symm]
  have hval : i * s.prod + k.val =
      (m :: s).prod + ((i - m) * s.prod + k.val) := by
    simp only [List.prod_cons]
    have hm : m + (i - m) = i := Nat.add_sub_cancel' h₀
    have hmul : i * s.prod = m * s.prod + (i - m) * s.prod := by
      rw [← Nat.add_mul, hm]
    omega
  have hidx : Fin.cast hprod ⟨i * s.prod + k.val, hlt'⟩ =
      Fin.natAdd (m :: s).prod ⟨(i - m) * s.prod + k.val, hq⟩ := by
    apply Fin.ext
    change i * s.prod + k.val = (m :: s).prod + ((i - m) * s.prod + k.val)
    exact hval
  calc
    _ = (A.data ++ B.data)[Fin.natAdd (m :: s).prod
        ⟨(i - m) * s.prod + k.val, hq⟩] := by
      simp only [hidx]
    _ = B.data ⟨(i - m) * s.prod + k.val, hq⟩ :=
      Fin.append_right A.data B.data ⟨(i - m) * s.prod + k.val, hq⟩

@[path]
private lemma batch
-- given
  (h₀ : j ≥ n)
  (h₁ : n + m > j)
  (A : Tensor α ([d] ++ n :: s))
  (B : Tensor α ([d] ++ m :: s))
  (i : Fin d) :
-- imply
  let : j - n < m := LtSub.of.Lt_Add.Ge h₀ h₁
  (A ++ B)[i, j] = B[i][j - n] := by
-- proof
  apply Eq.of.SEq
  apply (SEqGetS.of.SEq.GtLength (i := j) (by simp [Tensor.length]; omega) (SEq.of.Eq (GetAppend.eq.AppendGetS A B i))).trans
  apply SEq.of.Eq
  apply main h₀ h₁

@[path]
private lemma ndarray_batch
-- given
  (h₀ : j ≥ n)
  (h₁ : n + m > j)
  (A : NDArray α ([d] ++ n :: s))
  (B : NDArray α ([d] ++ m :: s))
  (i : Fin d) :
-- imply
  let : j - n < m := LtSub.of.Lt_Add.Ge h₀ h₁
  (A ++ B)[i, j] = B[i][j - n] := by
-- proof
  apply Eq.of.SEq
  apply (Tensor.SEqGetS.of.SEq.GtLength.ndarray (i := j) (by simp [NDArray.length]; omega) (SEq.of.Eq (Tensor.GetAppend.eq.AppendGetS.ndarray A B i))).trans
  apply SEq.of.Eq
  apply ndarray h₀ h₁


-- created on 2025-06-01
-- updated on 2026-12-22
