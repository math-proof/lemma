import Lemma.Tensor.GetBmm.as.BmmGetS.of.Eq
import Lemma.Tensor.GetResize_0.as.Get.of.GtLength_0
import Lemma.Tensor.SEqMatmulS.of.SEq.SEq
open Bool Tensor


/--
attribute generated:
- [path](?lemma=Tensor.Matmul.as.Bmm)
- [cast](?lemma=Tensor.Matmul.eq.Cast_Bmm)
-/
@[path, cast]
private lemma main
  [Mul α] [Add α] [Zero α]
-- given
  (X : Tensor α (s ++ [m, k]))
  (Y : Tensor α (s ++ [k, n])) :
-- imply
  X.matmul Y (by simp) ≃ X.bmm Y := by
-- proof
  induction s generalizing m k n with
  | nil =>
    unfold matmul
    rfl
  | cons h t ih =>
    unfold matmul
    simp
    apply SEqCast.of.SEq.Eq (by simp [List.broadcast_shape])
    apply SEq.of.All_SEqGetS.Eq.GtLength_0 (by simp)
    ·
      intro j
      simp
      erw [GetBmm.eq.Cast_BmmGetS.of.Eq.fin (b₀ := h) (b := t) (by simp) (i := ⟨j, by grind⟩)]
      apply SEq_Cast.of.SEq.Eq (by simp)
      ·
        erw [GetOfVector.eq.Get.fin]
        erw [Vector.GetMap₂.eq.BFnGetS.fin]
        simp
        have ih := ih (X.get ⟨j, by simpa [Tensor.length] using j.isLt⟩) (Y.get ⟨j, by simpa [Tensor.length] using j.isLt⟩)
        symm
        apply ih.symm.trans
        apply SEqMatmulS.of.SEq.SEq (by simp) <;>
        ·
          erw [GetToVector.eq.Get.fin]
          simp
          erw [GetResize_0.eq.Cast_Get.of.GtLength_0.fin (i := ⟨j, by grind⟩) (by grind)]
          simp
          rfl
    ·
      simp [List.broadcast_shape]

@[path, cast]
private lemma ndarray
  [Mul α] [Add α] [Zero α]
-- given
  (X : NDArray α (s ++ [m, k]))
  (Y : NDArray α (s ++ [k, n])) :
-- imply
  X.matmul Y (by simp) ≃ X.bmm Y := by
-- proof
  induction s generalizing m k n with
  | nil =>
    unfold NDArray.matmul
    rfl
  | cons h t ih =>
    unfold NDArray.matmul
    simp
    apply SEqCast.of.SEq.Eq (by simp [List.broadcast_shape])
    apply SEq.of.All_SEqGetS.Eq.GtLength_0.ndarray (by simp)
    ·
      intro j
      let j' : Fin (h ⊔ h) := ⟨j.val, by simpa [NDArray.length] using j.isLt⟩
      let j₀ : Fin h := ⟨j.val, by simpa [NDArray.length] using j.isLt⟩
      let v (i : Fin (h ⊔ h)) : NDArray α (List.broadcast_shape t t ++ [m, n]) :=
        ((X.resize ⟨0, by simp⟩ (h ⊔ h)).get (Fin.cast (by simp [NDArray.length]) i)).matmul
          ((Y.resize ⟨0, by simp⟩ (h ⊔ h)).get (Fin.cast (by simp [NDArray.length]) i)) (by simp)
      have h_of : (NDArray.OfVector v).get ⟨j'.val, by simpa [NDArray.length] using j'.isLt⟩ = v j' := by
        simpa [GetElem.getElem] using (GetOfVector.eq.Get.ndarray (v := v) (i := j'))
      change (NDArray.OfVector v).get ⟨j'.val, by simpa [NDArray.length] using j'.isLt⟩ ＝
        (X.bmm Y).get ⟨j₀.val, j₀.isLt⟩
      rw [h_of]
      have h1 : v j' ≃
        (X.get ⟨j₀.val, j₀.isLt⟩).matmul (Y.get ⟨j₀.val, j₀.isLt⟩) (by simp) := by
        apply SEqMatmulS.of.SEq.SEq.ndarray (by simp)
        ·
          have hr := GetResize_0.as.Get.of.GtLength_0.ndarray (h := by simp) X j₀ h
          change (X.resize ⟨0, by simp⟩ (h ⊔ h)).get (Fin.cast (by simp [NDArray.length]) j') ≃
            X.get ⟨j₀.val, j₀.isLt⟩
          exact hr
        ·
          have hr := GetResize_0.as.Get.of.GtLength_0.ndarray (h := by simp) Y j₀ h
          change (Y.resize ⟨0, by simp⟩ (h ⊔ h)).get (Fin.cast (by simp [NDArray.length]) j') ≃
            Y.get ⟨j₀.val, j₀.isLt⟩
          exact hr
      have h2 : (X.get ⟨j₀.val, j₀.isLt⟩).matmul (Y.get ⟨j₀.val, j₀.isLt⟩) (by simp) ≃
        (X.get ⟨j₀.val, j₀.isLt⟩).bmm (Y.get ⟨j₀.val, j₀.isLt⟩) := by
        exact ih _ _
      apply SEq.trans h1
      apply SEq.trans h2
      have hbmm := GetBmm.as.BmmGetS.of.Eq.ndarray (b₀ := h) (b := t) (by simp)
        (X := X) (Y := Y) (i := j₀)
      simpa [GetElem.getElem] using hbmm.symm
    ·
      simp [List.broadcast_shape]


-- created on 2026-07-10
-- updated on 2026-12-24
