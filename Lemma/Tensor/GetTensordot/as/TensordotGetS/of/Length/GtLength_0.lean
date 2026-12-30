import Lemma.Tensor.GetMatmul.as.MatmulGetS.of.Length.GtLength_0
import Lemma.Tensor.Tensordot.eq.Matmul.of.Length
open List Tensor
set_option maxHeartbeats 500000


/--
attribute generated:
- [path](?lemma=Tensor.GetTensordot.as.TensordotGetS.of.Length.GtLength_0)
- [fin](?lemma=Tensor.GetTensordot.as.TensordotGetS.of.Length.GtLength_0.fin)
- [cast](?lemma=Tensor.GetTensordot.eq.Cast_TensordotGetS.of.Length.GtLength_0)
- [cast.fin](?lemma=Tensor.GetTensordot.eq.Cast_TensordotGetS.of.Length.GtLength_0.fin)
-/
@[path, fin, cast, cast.fin]
private lemma main
  [Mul α] [Add α] [Zero α]
  {s s' : List ℕ}
-- given
  (h_s : s.length > 0)
  (h_len : s.length = s'.length)
  (X : Tensor α (s ++ [m, k]))
  (Y : Tensor α (s' ++ [k, n]))
  (i : Fin (s[0] ⊓ s'[0])) :
-- imply
  have h_X : s ++ [m, k] = (s[0] :: s.tail) ++ [m, k] := by
    simpa using congrArg (· ++ [m, k]) (EqConsGet_0Tail.GtLength_0 h_s).symm
  have h_Y : s' ++ [k, n] = (s'[0] :: s'.tail) ++ [k, n] := by
    simpa using congrArg (· ++ [k, n]) (EqConsGet_0Tail.GtLength_0 (h_len ▸ h_s)).symm
  let X' := cast (congrArg (Tensor α) h_X) X
  let Y' := cast (congrArg (Tensor α) h_Y) Y
  have h_i : i < (X.tensordot Y).length := by
    rw [Tensordot.eq.Matmul.of.Length h_len]
    rw [Length.eq.Get_0.of.GtLength_0 (by grind)]
    simp [List.broadcast_shape]
    grind
  have : i < s[0] := by grind
  have : i < s'[0] := by grind
  (X.tensordot Y)[i]'h_i ≃ X'[i].tensordot Y'[i] := by
-- proof
  intros h_X h_Y X' Y' h_i
  simp only [GetElem.getElem]
  have h_tensordot := Tensordot.eq.Matmul.of.Length h_len X Y
  rw [Get.of.Eq.GtLength_0 (by grind) h_tensordot ⟨i, by grind [List.broadcast_shape]⟩]
  rw [Tensordot.eq.Matmul.of.Length (by grind)
    (X'.get ⟨i, lt_of_lt_of_le i.isLt (min_le_left _ _)⟩)
    (Y'.get ⟨i, lt_of_lt_of_le i.isLt (min_le_right _ _)⟩)]
  apply GetMatmul.as.MatmulGetS.of.Length.GtLength_0.fin h_s h_len

@[path, cast]
private lemma ndarray
  [Mul α] [Add α] [Zero α]
  {s s' : List ℕ}
-- given
  (h_s : s.length > 0)
  (h_len : s.length = s'.length)
  (X : NDArray α (s ++ [m, k]))
  (Y : NDArray α (s' ++ [k, n]))
  (i : Fin (s[0] ⊓ s'[0])) :
-- imply
  have h_X : s ++ [m, k] = s[0] :: s.tail ++ [m, k] := by
    simpa using congrArg (· ++ [m, k]) (EqConsGet_0Tail.GtLength_0 h_s).symm
  have h_Y : s' ++ [k, n] = s'[0] :: s'.tail ++ [k, n] := by
    simpa using congrArg (· ++ [k, n]) (EqConsGet_0Tail.GtLength_0 (h_len ▸ h_s)).symm
  let X' := cast (congrArg (NDArray α) h_X) X
  let Y' := cast (congrArg (NDArray α) h_Y) Y
  have h_i : i < (X.tensordot Y).length := by
    rw [Tensordot.eq.Matmul.of.Length.ndarray h_len X Y]
    rw [Length.eq.Get_0.of.GtLength_0.ndarray (by grind)]
    simp [List.broadcast_shape, h_len]
    grind
  have : i < s[0] := by grind
  have : i < s'[0] := by grind
  (X.tensordot Y)[i]'h_i ≃ X'[i].tensordot Y'[i] := by
-- proof
  intros h_X h_Y X' Y' h_i
  simp only [GetElem.getElem]
  have h_tensordot := Tensordot.eq.Matmul.of.Length.ndarray h_len X Y
  rw [Get.of.Eq.GtLength_0.ndarray (by grind) h_tensordot ⟨i, by grind [List.broadcast_shape]⟩]
  rw [Tensordot.eq.Matmul.of.Length.ndarray (by grind)
    (X'.get ⟨i, lt_of_lt_of_le i.isLt (min_le_left _ _)⟩)
    (Y'.get ⟨i, lt_of_lt_of_le i.isLt (min_le_right _ _)⟩)]
  apply GetMatmul.as.MatmulGetS.of.Length.GtLength_0.ndarray h_s h_len

#ndarray_fin_providers ndarray


-- created on 2026-07-20
-- updated on 2026-12-26
