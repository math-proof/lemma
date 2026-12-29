import Lemma.Tensor.Matmul.as.OfVectorMap₂_CastS_ToVector.of.Get_0.Length.GtLength_0
import Lemma.Tensor.SEqMatmulS.of.SEq.SEq
open Bool List Tensor Vector


/--
attribute generated:
- [path](?lemma=Tensor.GetMatmul.as.MatmulCastS_Get.of.Eq.Length.GtLength_0)
- [fin](?lemma=Tensor.GetMatmul.as.MatmulCastS_Get.of.Eq.Length.GtLength_0.fin)
-/
@[path, fin]
private lemma main
  [Mul α] [Add α] [Zero α]
  {s s' : List ℕ}
-- given
  (h : s.length > 0)
  (h_length : s.length = s'.length)
  (h_0 : s[0] = s'[0])
  (X : Tensor α (s ++ [m, n]))
  (Y : Tensor α (s' ++ [n, k]))
  (i : Fin s[0]) :
-- imply
  let Xi : Tensor α (s.tail ++ [m, n]) := cast
    (by rw [TailAppend.eq.AppendTail.of.GtLength_0 (by grind)])
    (X.get ⟨i, GtLength.of.GtLength_0 (by grind) X ⟨i, by grind⟩⟩)
  let Yi : Tensor α (s'.tail ++ [n, k]) := cast
    (by rw [TailAppend.eq.AppendTail.of.GtLength_0 (by grind)])
    (Y.get ⟨i, GtLength.of.GtLength_0 (by grind) Y ⟨i, by grind⟩⟩)
  have h_i : i < (X.matmul Y h_length).length := by
    rw [Length.eq.Get_0.of.GtLength_0 (by grind)]
    simp [List.broadcast_shape]
    grind
  (X.matmul Y (by grind)).get ⟨i, h_i⟩ ≃ Xi.matmul Yi (by simp; grind) := by
-- proof
  intro Xi Yi h_i
  have := Matmul.as.OfVectorMap₂_CastS_ToVector.of.Get_0.Length.GtLength_0 h h_length h_0 X Y
  simp at this
  have := SEqGetS.of.SEq.GtLength.fin h_i this (i := i)
  simp at this
  apply this.trans
  erw [GetOfVector.eq.Get.fin]
  simp [Xi, Yi]
  erw [Vector.GetMap₂.eq.BFnGetS.fin]
  apply SEqMatmulS.of.SEq.SEq
  repeat {
    apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
    ·
      grind
    ·
      grind
    ·
      erw [GetCast.eq.Get.of.Eq.fin]
      ·
        simp [Tensor.get]
        simp only [GetElem.getElem]
        rfl
      ·
        rw [HeadD.eq.Get_0.of.GtLength_0 (by grind)]
        grind
  }

@[path]
private lemma ndarray
  [Mul α] [Add α] [Zero α]
  {s s' : List ℕ}
-- given
  (h : s.length > 0)
  (h_length : s.length = s'.length)
  (h_0 : s[0] = s'[0])
  (X : NDArray α (s ++ [m, n]))
  (Y : NDArray α (s' ++ [n, k]))
  (i : Fin s[0]) :
-- imply
  let Xi : NDArray α (s.tail ++ [m, n]) := cast
    (by rw [TailAppend.eq.AppendTail.of.GtLength_0 (by grind)])
    (X.get ⟨i, GtLength.of.GtLength_0.ndarray (by grind) X ⟨i, by grind⟩⟩)
  let Yi : NDArray α (s'.tail ++ [n, k]) := cast
    (by rw [TailAppend.eq.AppendTail.of.GtLength_0 (by grind)])
    (Y.get ⟨i, GtLength.of.GtLength_0.ndarray (by grind) Y ⟨i, by grind⟩⟩)
  have h_i : i < (X.matmul Y h_length).length := by
    rw [Length.eq.Get_0.of.GtLength_0.ndarray (by simp) (X.matmul Y h_length)]
    simp [List.broadcast_shape, h_length]
    grind
  (X.matmul Y (by grind)).get ⟨i, h_i⟩ ≃ Xi.matmul Yi (by simp; grind) := by
-- proof
  intro Xi Yi h_i
  cases s with
  | nil => simp at h
  | cons s₀ t =>
    cases s' with
    | nil => simp [List.length] at h_length
    | cons s₀' t' =>
      have hDep := Matmul.as.OfVectorMap₂_CastS_ToVector.of.Get_0.Length.GtLength_0.ndarray h h_length h_0 X Y
      simp at hDep
      have hGet := SEqGetS.of.SEq.GtLength.ndarray h_i hDep (i := i.val)
      simp at hGet
      apply hGet.trans
      erw [GetOfVector.eq.Get.ndarray]
      simp only [GetElem.getElem, Function.map₂]
      apply SEqMatmulS.of.SEq.SEq.ndarray
      ·
        apply Bool.SEq.of.Eq
        simp only [Xi]
        erw [Vector.GetCast.eq.Get.of.Eq.fun]
        have hA := GetToVector.eq.Get.ndarray (X := X) i
        convert hA
        rfl
        all_goals rfl
      ·
        apply Bool.SEq.of.Eq
        simp only [Yi]
        erw [Vector.GetCast.eq.Get.of.Eq.fun]
        let jY : Fin s₀' := i.cast h_0
        have hB := GetToVector.eq.Get.ndarray (X := Y) jY
        convert hB
        rfl
        all_goals simpa using h_0.symm


-- created on 2026-01-11
-- updated on 2026-12-25
