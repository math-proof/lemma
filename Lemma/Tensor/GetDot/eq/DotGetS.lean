import Lemma.Nat.EqMod_1'0
import Lemma.Nat.Mul.of.Eq.Eq
import Lemma.Tensor.Dot.eq.SumMul
import Lemma.Tensor.Dot.eq.SumMul__0
import Lemma.Tensor.EqGetUnsqueeze_0
import Lemma.Tensor.Sum.of.Eq
import Lemma.Tensor.GetMul.eq.MulGetS
import Lemma.Tensor.GetRepeat.as.RepeatGet.of.GtGet_0.GtVal_0
import Lemma.Tensor.GetSum_2.eq.SumGet__0
import Lemma.Tensor.GetUnsqueeze.as.UnsqueezeGet.of.GtGet_0.GtLength_0
open Bool Nat Tensor
set_option maxHeartbeats 625000


private lemma get_mul
  [Mul α]
-- given
  (A B : Tensor α [m, n, k])
  (i : Fin m)
  (j : Fin n) :
-- imply
  ((A * B).get ⟨i, i.isLt⟩).get ⟨j, j.isLt⟩ =
    ((A.get ⟨i, i.isLt⟩).get ⟨j, j.isLt⟩) * ((B.get ⟨i, i.isLt⟩).get ⟨j, j.isLt⟩) := by
-- proof
  have h1 := GetMul.eq.MulGetS A B i
  have h2 := GetMul.eq.MulGetS (A.get ⟨i, i.isLt⟩) (B.get ⟨i, i.isLt⟩) j
  simp [GetElem.getElem] at h1 h2
  exact (congrArg (fun t => t.get ⟨j, j.isLt⟩) h1).trans h2

private lemma ndarray_get_mul
  [Mul α]
-- given
  (A B : NDArray α [m, n, k])
  (i : Fin m)
  (j : Fin n) :
-- imply
  ((A * B).get i).get j =
    (A.get i).get j * (B.get i).get j := by
-- proof
  have h1 := GetMul.eq.MulGetS.ndarray A B i
  have h2 := GetMul.eq.MulGetS.ndarray (A.get i) (B.get i) j
  simp [GetElem.getElem] at h1 h2
  exact (congrArg (fun t => t.get j) h1).trans h2

private lemma factor_a
  [Mul α]
-- given
  (A : Tensor α [m, k])
  (i : Fin m)
  (j : Fin n) :
-- imply
  (((cast (congrArg (Tensor α) (by simp)) ((A.unsqueeze 1).repeat ⟨1, by grind⟩ n) : Tensor α [m, n, k]).get ⟨i, by simp [Tensor.length]⟩).get ⟨j, by simp [Tensor.length]⟩) =
    A.get ⟨i, i.isLt⟩ := by
-- proof
  apply Eq.of.SEq
  apply (SEqGetS.of.SEq.GtLength (by simp [Tensor.length])
    (GetCast.as.Get.of.Eq.GtLength_0.right.fin
      (s' := [m, n, k]) (by grind) (by simp)
      ((A.unsqueeze 1).repeat ⟨1, by grind⟩ n)
      ⟨i, by simp⟩)).trans
  apply (SEqGetS.of.SEq.GtLength (by simp [Tensor.length])
    (GetRepeat.as.RepeatGet.of.GtGet_0.GtVal_0.fin
      (by grind) (by grind)
      (A.unsqueeze 1) n)).trans
  apply (GetRepeat_0.as.Get_Mod_Get.of.GtMul_Get.GtLength_0.fin
    (s := [1, k]) (by simp) (by grind)
    ((A.unsqueeze 1).get ⟨i, by simp [Tensor.length]⟩)).trans
  simp [EqMod_1'0]
  apply (SEqGetS.of.SEq.GtLength (i := 0) (by simp [Tensor.length])
    (GetUnsqueeze.as.UnsqueezeGet.of.GtGet_0.GtLength_0
      (s := [m, k]) (by simp) i.isLt A 0)).trans
  apply SEq.of.Eq
  apply EqGetUnsqueeze_0

private lemma ndarray_factor_a
  [Mul α]
-- given
  (A : NDArray α [m, k])
  (i : Fin m)
  (j : Fin n) :
-- imply
  (((cast (congrArg (NDArray α) (by simp)) ((A.unsqueeze 1).repeat ⟨1, by simp⟩ n)
      : NDArray α [m, n, k]).get i).get j)
    = A.get i := by
-- proof
  apply Eq.of.SEq
  let U := A.unsqueeze 1
  let R := U.repeat ⟨1, by simp⟩ n
  let C : NDArray α [m, n, k] := cast (congrArg (NDArray α) (by simp)) R
  let X := U.get ⟨i.val, i.isLt⟩
  let W := (A.get i).unsqueeze 0
  have hc :=
    GetCast.as.Get.of.Eq.GtLength_0.ndarray_right
      (s' := [m, n, k]) (by simp) (by simp) R i
  have hr :=
    GetRepeat.as.RepeatGet.of.GtGet_0.GtVal_0.ndarray
      (s := [m, 1, k]) (d := (1 : Fin 3)) Nat.zero_lt_one i.isLt U n
  have hm :=
    GetRepeat_0.as.Get_Mod_Get.of.GtMul_Get.GtLength_0.ndarray
      (s := [1, k]) (n := n) (i := j.val)
      (by simp) (by grind) X
  simp [EqMod_1'0] at hm
  exact
    ((SEqGetS.of.SEq.GtLength.ndarray
        (A := C.get i) (i := j.val) j.isLt (hc.trans hr)).trans hm).trans
      ((SEqGetS.of.SEq.GtLength.ndarray
          (A := W) (i := 0) Nat.zero_lt_one
          (GetUnsqueeze.as.UnsqueezeGet.of.GtGet_0.GtLength_0.ndarray
            (s := [m, k]) (by simp) i.isLt A 0).symm).symm.trans
        (SEq.of.Eq (EqGetUnsqueeze_0.ndarray (A.get i))))

private lemma factor_b
  [Mul α]
-- given
  (B : Tensor α [k, n])
  (i : Fin m)
  (j : Fin n) :
-- imply
  (((cast (congrArg (Tensor α) (by simp)) ((Bᵀ.unsqueeze 0).repeat ⟨0, by simp⟩ m) : Tensor α [m, n, k]).get ⟨i, by simp [Tensor.length]⟩).get ⟨j, by simp [Tensor.length]⟩) =
    Bᵀ.get ⟨j, j.isLt⟩ := by
-- proof
  apply Eq.of.SEq
  apply SEqGetS.of.SEq.GtLength (by simp [Tensor.length])
  apply (GetCast.as.Get.of.Eq.GtLength_0.right.fin
    (s' := [m, n, k]) (by grind) (by simp)
    ((Bᵀ.unsqueeze 0).repeat ⟨0, by simp⟩ m)
    ⟨i, by simp⟩).trans
  apply (GetRepeat_0.as.Get_Mod_Get.of.GtMul_Get.GtLength_0.fin
    (s := [1, n, k]) (by simp) (by grind)
    (Bᵀ.unsqueeze 0)).trans
  simp [EqMod_1'0]
  apply SEq.of.Eq
  apply EqGetUnsqueeze_0

private lemma ndarray_factor_b
  [Mul α]
-- given
  (B : NDArray α [k, n])
  (i : Fin m)
  (j : Fin n) :
-- imply
  (((cast (congrArg (NDArray α) (by simp)) ((B.T.unsqueeze 0).repeat ⟨0, by simp⟩ m)
      : NDArray α [m, n, k]).get i).get j)
    = B.T.get j := by
-- proof
  apply Eq.of.SEq
  let Bt := B.T
  let U := Bt.unsqueeze 0
  let R := U.repeat ⟨0, by simp⟩ m
  let C : NDArray α [m, n, k] := cast (congrArg (NDArray α) (by simp)) R
  have hc :=
    GetCast.as.Get.of.Eq.GtLength_0.ndarray_right
      (s' := [m, n, k]) (by simp) (by simp) R i
  have hm := GetRepeat_0.as.Get_Mod_Get.of.GtMul_Get.GtLength_0.ndarray
    (s := [1, n, k]) (n := m) (i := i.val)
    (by simp) (by grind) U
  simp [EqMod_1'0] at hm
  exact SEqGetS.of.SEq.GtLength.ndarray
    (A := C.get i) (B := Bt) (i := j.val) j.isLt
    (hc.trans (hm.trans (SEq.of.Eq (EqGetUnsqueeze_0.ndarray Bt))))

/--
attribute generated:
- [path](?lemma=Tensor.GetDot.eq.DotGetS)
- [fin](?lemma=Tensor.GetDot.eq.DotGetS.fin)
-/
@[path, fin]
private lemma main
  [Mul α] [Add α] [Zero α]
-- given
  (A : Tensor α [m, k])
  (B : Tensor α [k, n])
  (i : Fin m)
  (j : Fin n) :
-- imply
  (A ⬝ᵥ B)[i, j] = A[i] ⬝ᵥ Bᵀ[j] := by
-- proof
  rw [Dot.eq.SumMul]
  let Ai : Tensor α [k] := A[i]
  let Bj : Tensor α [k] := Bᵀ[j]
  have := Dot.eq.SumMul__0 Ai Bj
  simp [Ai, Bj] at this
  erw [this]
  simp [GetElem.getElem]
  erw [GetSum_2.eq.SumGet__0.fin]
  apply Sum.of.Eq (i := 0)
  have hmul := get_mul
    (cast (congrArg (Tensor α) (by simp)) ((A.unsqueeze 1).repeat ⟨1, by grind⟩ n) : Tensor α [m, n, k])
    (cast (congrArg (Tensor α) (by simp)) ((Bᵀ.unsqueeze 0).repeat ⟨0, by simp⟩ m) : Tensor α [m, n, k])
    ⟨i, i.isLt⟩ ⟨j, j.isLt⟩
  refine hmul.trans ?_
  exact Mul.of.Eq.Eq (factor_a A i j) (factor_b B i j)

@[path]
private lemma ndarray
  [Mul α] [Add α] [Zero α]
-- given
  (A : NDArray α [m, k])
  (B : NDArray α [k, n])
  (i : Fin m)
  (j : Fin n) :
-- imply
  (A ⬝ᵥ B)[i][j] = A[i] ⬝ᵥ B.T[j] := by
-- proof
  rw [Dot.eq.SumMul.ndarray]
  let Ab : NDArray α [m, n, k] :=
    cast (congrArg (NDArray α) (by simp)) ((A.unsqueeze 1).repeat ⟨1, by simp⟩ n)
  let Bb : NDArray α [m, n, k] :=
    cast (congrArg (NDArray α) (by simp)) ((B.T.unsqueeze 0).repeat ⟨0, by simp⟩ m)
  let Ai := A[i]
  let Bj := B.T[j]
  have hsm := Dot.eq.SumMul__0.ndarray Ai Bj
  simp [Ai, Bj] at hsm
  erw [hsm]
  erw [GetSum_2.eq.SumGet__0.ndarray (X := Ab * Bb) (i := i) (j := j)]
  apply Sum.of.Eq.ndarray (i := 0)
  refine (ndarray_get_mul Ab Bb i j).trans ?_
  exact Mul.of.Eq.Eq (ndarray_factor_a A i j) (ndarray_factor_b B i j)


-- created on 2025-06-22
-- updated on 2026-12-26
