import Def.Tensor.Tensor_MatmulShape.Tensor
import Lemma.Tensor.Cast_ResizeCast_0.eq.Zero
import Lemma.Tensor.EqBmm_0'0
import Lemma.Tensor.Select0.eq.Zero
import Lemma.List.Set_0.eq.Cons_Tail.of.GtLength_0
import Lemma.List.SetAppend.eq.Append_Set.of.LeLength
open Tensor List


@[path]
private lemma main
  [NonUnitalNonAssocSemiring α]
  {n k₀ : ℕ} {t : List ℕ}
-- given
  (X : Tensor α [n]) (n' : ℕ) :
-- imply
  X.einsum (0 : Tensor α (n' :: k₀ :: t)) =
    (0 : Tensor α (List.matmul_shape [n] (n' :: k₀ :: t))) := by
-- proof
  unfold Tensor.einsum
  rw [dite_eq_right (by simp), dite_eq_right (by simp), dite_eq_left (by simp)]
  simp (config := { zeta := true }) only []
  rw [dite_eq_right (by simp)]
  let bs' := (n' :: k₀ :: t).take ((n' :: k₀ :: t).length - 2)
  let nn1 := (n' :: k₀ :: t)[t.length]
  let nn := n ⊔ nn1
  let kk := (n' :: k₀ :: t)[(n' :: k₀ :: t).length - 1]
  let Xr0 : Tensor α [nn] :=
    cast (congrArg (Tensor α) rfl) (X.resize ⟨0, by grind⟩ nn)
  let Xr : Tensor α (bs' ++ [1, nn]) :=
    Xr0.reshape (bs' ++ [1, nn]) (by simp)
  have hs1 : (n' :: k₀ :: t) = bs' ++ [nn1, kk] :=
    (EqAppendTake__ListGet.of.GeLength_2
      (s := n' :: k₀ :: t) (by simp)).symm
  let d : Fin (bs' ++ [nn1, kk]).length := ⟨bs'.length, by grind⟩
  have hs2 :
    (bs' ++ [nn1, kk]).set d nn = bs' ++ [nn, kk] := by
    rw [SetAppend.eq.Append_Set.of.LeLength (Nat.le_refl _)
      [nn1, kk] nn]
    have hsub : (bs'.length - bs'.length) = 0 := by omega
    rw [hsub, Set_0.eq.Cons_Tail.of.GtLength_0 (by simp)]
    simp
  let Yt :=
    cast (congrArg (Tensor α) hs2)
      ((cast (congrArg (Tensor α) hs1)
        (0 : Tensor α (n' :: k₀ :: t))).resize d nn)
  have hY : Yt = 0 :=
    Cast_ResizeCast_0.eq.Zero (d := d) (n := nn)
      (congrArg (Tensor α) hs1) hs1
      (congrArg (Tensor α) hs2) hs2
  have hb : Xr.bmm Yt = 0 :=
    (congrArg (fun Y => Xr.bmm Y) hY).trans Xr.EqBmm_0'0
  have hor : (n' :: k₀ :: t).length - 2 < (bs' ++ [1, kk]).length := by
    simp [bs', List.length_append]; omega
  let or : Fin (bs' ++ [1, kk]).length :=
    ⟨(n' :: k₀ :: t).length - 2, hor⟩
  have hlen : bs'.length = (n' :: k₀ :: t).length - 2 := by
    simp [bs', List.length_take]; omega
  have hle : bs'.length ≤ (↑or : ℕ) := by
    rw [hlen]
  have hi : 0 < (bs' ++ [1, kk])[(↑or : ℕ)] := by
    rw [List.getElem_append_right hle]
    simp [hlen, or]
  let i : Fin (bs' ++ [1, kk])[or] := ⟨0, hi⟩
  have hp : (bs' ++ [1, kk]).eraseIdx ((n' :: k₀ :: t).length - 2) =
      List.matmul_shape [n] (n' :: k₀ :: t) := by
    unfold List.matmul_shape
    rw [dite_eq_right (by simp), dite_eq_right (by simp), dite_eq_left (by simp)]
    simp [bs', kk]
    rw [EraseIdxAppend.eq.Append_EraseIdx.of.LeLength (by grind)]
    simp only [EraseIdx.eq.Append_Drop_Add_1]
    have hmin : t.length ⊓ (t.length + 2) = t.length := by
      rw [Nat.min_eq_left (by omega)]
    simp [hmin]
    exact (Drop_SubLength_1.eq.Get_SubLength_1.GtLength_0 (by simp)).symm
  have hz : cast (congrArg (Tensor α) hp) ((Xr.bmm Yt).select or i) = 0 :=
    (congrArg (fun Z => cast (congrArg (Tensor α) hp) (Z.select or i)) hb).trans
      ((congrArg (fun t => cast (congrArg (Tensor α) hp) t)
          (Select0.eq.Zero (o := or) i)).trans
        (EqCast_0'0.of.Eq hp))
  convert hz
  · simp
  ·
    simp (config := { zeta := true }) only [Xr0, Xr, bs']
    rfl
  · simp

@[path]
private lemma ndarray
  [NonUnitalNonAssocSemiring α]
  {n k₀ : ℕ} {t : List ℕ}
-- given
  (X : NDArray α [n]) (n' : ℕ) :
-- imply
  X.einsum (0 : NDArray α (n' :: k₀ :: t)) =
    (0 : NDArray α (List.matmul_shape [n] (n' :: k₀ :: t))) := by
-- proof
  unfold NDArray.einsum
  rw [dite_eq_right (by simp), dite_eq_right (by simp), dite_eq_left (by simp)]
  simp (config := { zeta := true }) only []
  rw [dite_eq_right (by simp)]
  let bs' := (n' :: k₀ :: t).take ((n' :: k₀ :: t).length - 2)
  let nn1 := (n' :: k₀ :: t)[t.length]
  let nn := n ⊔ nn1
  let kk := (n' :: k₀ :: t)[(n' :: k₀ :: t).length - 1]
  let Xr0 : NDArray α [nn] :=
    cast (congrArg (NDArray α) rfl) (X.resize ⟨0, by grind⟩ nn)
  let Xr : NDArray α (bs' ++ [1, nn]) :=
    Xr0.reshape (bs' ++ [1, nn]) (by simp)
  have hs1 : (n' :: k₀ :: t) = bs' ++ [nn1, kk] :=
    (EqAppendTake__ListGet.of.GeLength_2
      (s := n' :: k₀ :: t) (by simp)).symm
  let d : Fin (bs' ++ [nn1, kk]).length := ⟨bs'.length, by grind⟩
  have hs2 :
    (bs' ++ [nn1, kk]).set d nn = bs' ++ [nn, kk] := by
    rw [SetAppend.eq.Append_Set.of.LeLength (Nat.le_refl _)
      [nn1, kk] nn]
    have hsub : (bs'.length - bs'.length) = 0 := by omega
    rw [hsub, Set_0.eq.Cons_Tail.of.GtLength_0 (by simp)]
    simp
  let Yt :=
    cast (congrArg (NDArray α) hs2)
      ((cast (congrArg (NDArray α) hs1)
        (0 : NDArray α (n' :: k₀ :: t))).resize d nn)
  have hY : Yt = 0 :=
    Cast_ResizeCast_0.eq.Zero.ndarray (d := d) (n := nn)
      (congrArg (NDArray α) hs1) hs1
      (congrArg (NDArray α) hs2) hs2
  have hb : Xr.bmm Yt = 0 :=
    (congrArg (fun Y => Xr.bmm Y) hY).trans (EqBmm_0'0.ndarray Xr)
  have hor : (n' :: k₀ :: t).length - 2 < (bs' ++ [1, kk]).length := by
    simp [bs', List.length_append]; omega
  let or : Fin (bs' ++ [1, kk]).length :=
    ⟨(n' :: k₀ :: t).length - 2, hor⟩
  have hlen : bs'.length = (n' :: k₀ :: t).length - 2 := by
    simp [bs', List.length_take]; omega
  have hle : bs'.length ≤ (↑or : ℕ) := by
    rw [hlen]
  have hi : 0 < (bs' ++ [1, kk])[(↑or : ℕ)] := by
    rw [List.getElem_append_right hle]
    simp [hlen, or]
  let i : Fin (bs' ++ [1, kk])[or] := ⟨0, hi⟩
  have hp : (bs' ++ [1, kk]).eraseIdx ((n' :: k₀ :: t).length - 2) =
      List.matmul_shape [n] (n' :: k₀ :: t) := by
    unfold List.matmul_shape
    rw [dite_eq_right (by simp), dite_eq_right (by simp), dite_eq_left (by simp)]
    simp [bs', kk]
    rw [EraseIdxAppend.eq.Append_EraseIdx.of.LeLength (by grind)]
    simp only [EraseIdx.eq.Append_Drop_Add_1]
    have hmin : t.length ⊓ (t.length + 2) = t.length := by
      rw [Nat.min_eq_left (by omega)]
    simp [hmin]
    exact (Drop_SubLength_1.eq.Get_SubLength_1.GtLength_0 (by simp)).symm
  have hz : cast (congrArg (NDArray α) hp) ((Xr.bmm Yt).select or i) = 0 :=
    (congrArg (fun Z => cast (congrArg (NDArray α) hp) (Z.select or i)) hb).trans
      ((congrArg (fun t => cast (congrArg (NDArray α) hp) t)
          (Select0.eq.Zero.ndarray (o := or) i)).trans
        (EqCast_0'0.of.Eq.ndarray hp))
  convert hz
  · simp
  ·
    simp (config := { zeta := true }) only [Xr0, Xr, bs']
    rfl
  · simp


-- created on 2026-09-16
-- updated on 2026-12-22
