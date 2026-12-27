import Lemma.Tensor.GetBmm.eq.BmmGetS
import Lemma.Tensor.LengthBmm.eq.Length
import Lemma.Tensor.SEqBmmS.of.SEq.SEq
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.GetBmm.as.BmmGetS.of.Eq)
- [fin](?lemma=Tensor.GetBmm.as.BmmGetS.of.Eq.fin)
- [cast](?lemma=Tensor.GetBmm.eq.Cast_BmmGetS.of.Eq)
- [cast.fin](?lemma=Tensor.GetBmm.eq.Cast_BmmGetS.of.Eq.fin)
-/
@[path, fin, cast, cast.fin]
private lemma main
  [Mul α] [Add α] [Zero α]
-- given
  (h : bz = b₀ :: b)
  (X : Tensor α (bz ++ [m, k]))
  (Y : Tensor α (bz ++ [k, n]))
  (i : Fin b₀) :
-- imply
  have h_X : bz ++ [m, k] = b₀ :: b ++ [m, k] := by rw [h]
  have h_Y : bz ++ [k, n] = b₀ :: b ++ [k, n] := by rw [h]
  let X' := cast (congrArg (Tensor α) h_X) X
  let Y' := cast (congrArg (Tensor α) h_Y) Y
  have h_i : i < (X.bmm Y).length := by
    rw [LengthBmm.eq.Length]
    rw [Length.eq.Get_0.of.GtLength_0 (by simp)]
    grind
  (X.bmm Y)[i] ≃ X'[i].bmm Y'[i] := by
-- proof
  intros h_X h_Y X' Y' h_i
  rw [BmmGetS.eq.GetBmm]
  simp [X', Y']
  simp only [GetElem.getElem]
  apply SEqGetS.of.SEq.GtLength (by grind)
  apply SEqBmmS.of.SEq.SEq
  repeat aesop

@[path, cast]
private lemma ndarray
  [Mul α] [Add α] [Zero α]
-- given
  (h : bz = b₀ :: b)
  (X : NDArray α (bz ++ [m, k]))
  (Y : NDArray α (bz ++ [k, n]))
  (i : Fin b₀) :
-- imply
  have h_X : bz ++ [m, k] = b₀ :: b ++ [m, k] := by rw [h]
  have h_Y : bz ++ [k, n] = b₀ :: b ++ [k, n] := by rw [h]
  let X' := cast (congrArg (NDArray α) h_X) X
  let Y' := cast (congrArg (NDArray α) h_Y) Y
  have h_i : i < (X.bmm Y).length := by
    rw [LengthBmm.eq.Length.ndarray]
    rw [Length.eq.Get_0.of.GtLength_0.ndarray (by simp)]
    grind
  (X.bmm Y)[i] ≃ X'[i].bmm Y'[i] := by
-- proof
  intros h_X h_Y X' Y' h_i
  rw [← GetBmm.eq.BmmGetS.ndarray X' Y' i]
  simp [X', Y']
  simp only [GetElem.getElem]
  apply SEqGetS.of.SEq.GtLength.ndarray (by grind)
  apply SEqBmmS.of.SEq.SEq.ndarray
  ·
    change SEq _ _
    exact ⟨h_X, (cast_heq _ _).symm⟩
  ·
    change SEq _ _
    exact ⟨h_Y, (cast_heq _ _).symm⟩

#ndarray_fin_providers ndarray


-- created on 2026-07-03
-- updated on 2026-12-27
