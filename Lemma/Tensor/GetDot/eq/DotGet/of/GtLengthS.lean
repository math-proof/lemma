import Lemma.List.EqAppendTake_SubLength_1Get.GtLength_0
import Lemma.Tensor.GetDot.as.DotGet.of.GtLengthS
import Lemma.Tensor.GetDot.eq.DotGet.of.Ne_Nil
open Bool List Tensor


/--
attribute generated:
- [path](?lemma=Tensor.GetDot.eq.DotGet.of.GtLengthS)
- [fin](?lemma=Tensor.GetDot.eq.DotGet.of.GtLengthS.fin)
-/
@[path, fin]
private lemma main
  [Mul α] [Add α] [Zero α]
-- given
  (h_len : s.length > s'.length)
  (X : Tensor α (n :: s))
  (Y : Tensor α (n' :: s'))
  (i : Fin n) :
-- imply
  (X ⬝ᵥ Y)[i]'(GtLengthDot.of.LeLengthS.Ne_Nil (by grind) (by omega) X Y i) ≃ X[i] ⬝ᵥ Y := by
-- proof
  have := h_len
  have h_s : s ≠ [] := by grind
  match s' with
  | [] =>
    apply GetDot.eq.DotGet.of.Ne_Nil.une h_s
  | [k'] =>
    apply GetDot.eq.DotGet.of.Ne_Nil h_s
  | s₀ :: s₁ :: tl =>
    let ys : List ℕ := n' :: s₀ :: s₁ :: tl
    have hXt := EqAppendTake_SubLength_1Get.GtLength_0 (show s.length > 0 by grind)
    let hX := congrArg (n :: ·) hXt
    let hY := EqAppendTake__ListGet.of.GeLength_2 (show ys.length ≥ 2 by grind)
    let X' := cast (congrArg (Tensor α) hX.symm) X
    let Y' := cast (congrArg (Tensor α) hY.symm) Y
    have h_get := GetDot.as.DotGet.of.GtLengthS (by grind) X' Y' i
    have hY_seq := (SEqCast.of.Eq hY.symm) Y
    have hX_seq := (SEqCast.of.Eq hX.symm) X
    have h_dotY := SEqDotS.of.SEq.left hY_seq X'
    have h_dotX := SEqDotS.of.SEq hX_seq Y
    have h_dot := SEq.trans h_dotY h_dotX
    have h_w := GtLengthDot.of.LeLengthS.Ne_Nil (by grind) (by omega) X Y i
    rw [← Length.of.SEq h_dot] at h_w
    apply (SEqGetS.of.SEq.GtLength h_w h_dot).symm.trans (h_get.trans _)
    apply (SEqDotS.of.SEq.left hY_seq X'[i]).trans (SEqDotS.of.SEq _ Y)
    apply SEqGetS.of.SEq.GtLength i.isLt hX_seq

@[path]
private lemma ndarray
  [Mul α] [Add α] [Zero α]
-- given
  (h_len : s.length > s'.length)
  (X : NDArray α (n :: s))
  (Y : NDArray α (n' :: s'))
  (i : Fin n) :
-- imply
  (X ⬝ᵥ Y)[i]'(GtLengthDot.of.LeLengthS.Ne_Nil.ndarray (by grind) (by omega) X Y i) ≃ X[i] ⬝ᵥ Y := by
-- proof
  have := h_len
  have h_s : s ≠ [] := by grind
  match s' with
  | [] =>
    apply GetDot.eq.DotGet.of.Ne_Nil.ndarray_une h_s
  | [k'] =>
    apply GetDot.eq.DotGet.of.Ne_Nil.ndarray h_s
  | s₀ :: s₁ :: tl =>
    let ys : List ℕ := n' :: s₀ :: s₁ :: tl
    have hXt := EqAppendTake_SubLength_1Get.GtLength_0 (show s.length > 0 by grind)
    let hX := congrArg (n :: ·) hXt
    let hY := EqAppendTake__ListGet.of.GeLength_2 (show ys.length ≥ 2 by grind)
    let X' := cast (congrArg (NDArray α) hX.symm) X
    let Y' := cast (congrArg (NDArray α) hY.symm) Y
    have h_get := GetDot.as.DotGet.of.GtLengthS.ndarray (by grind) X' Y' i
    have hY_seq := (SEqCast.of.Eq hY.symm) Y
    have hX_seq := (SEqCast.of.Eq hX.symm) X
    have h_dotY := SEqDotS.of.SEq.ndarray_left hY_seq X'
    have h_dotX := SEqDotS.of.SEq.ndarray hX_seq Y
    have h_dot := SEq.trans h_dotY h_dotX
    have h_w := GtLengthDot.of.LeLengthS.Ne_Nil.ndarray (by grind) (by omega) X Y i
    rw [← Length.of.SEq.ndarray h_dot] at h_w
    apply (SEqGetS.of.SEq.GtLength.ndarray h_w h_dot).symm.trans (h_get.trans _)
    apply (SEqDotS.of.SEq.ndarray_left hY_seq X'[i]).trans (SEqDotS.of.SEq.ndarray _ Y)
    apply SEqGetS.of.SEq.GtLength.ndarray i.isLt hX_seq


-- created on 2026-01-04
-- updated on 2026-12-30
