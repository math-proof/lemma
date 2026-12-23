import Lemma.Bool.SEqCast.of.Eq
import Lemma.Tensor.T.as.Permute__Neg1.of.GtLength_0
open Bool List Tensor


/--
attribute generated:
- [path](?lemma=Tensor.SEqT.of.LeLength_1)
- [cast](?lemma=Tensor.T.eq.Cast.of.LeLength_1)
-/
@[path, cast]
private lemma main
-- given
  (h : s.length ≤ 1)
  (X : Tensor α s) :
-- imply
  Xᵀ ≃ X := by
-- proof
  if h : s.length = 1 then
    match s with
    | [n] =>
      rw [T.eq.Cast_Permute__Neg1.of.GtLength_0 (by grind)]
      apply SEqCast.of.SEq.Eq
      ·
        simp
        erw [Permute__Neg.of.Le (by grind)]
        simp [EqPermute]
      ·
        simp
        erw [Permute__Neg.eq.Cast.of.Le (by grind)]
        simp
        apply SEqCast.of.SEq.Eq
        ·
          simp [EqPermute]
          erw [Permute__Neg.of.Le (by grind)]
          simp [EqPermute]
        ·
          apply SEqPermute
  else
    have h : s.length = 0 := by omega
    match s with
    | [] =>
      unfold Tensor.T
      simp
      unfold Tensor.transpose
      simp
      apply SEqCast.of.Eq
      rfl

@[path, cast]
private lemma ndarray
-- given
  (h : s.length ≤ 1)
  (X : NDArray α s) :
-- imply
  X.T ≃ X := by
-- proof
  if h : s.length = 1 then
    match s with
    | [n] =>
      rw [T.eq.Cast_Permute__Neg1.of.GtLength_0.ndarray (by grind)]
      apply SEqCast.of.SEq.Eq
      ·
        simp
        erw [Permute__Neg.of.Le (by grind)]
        simp [EqPermute]
      ·
        simp
        erw [Permute__Neg.eq.Cast.of.Le.ndarray (by grind)]
        simp
        apply SEqCast.of.SEq.Eq
        ·
          simp [EqPermute]
          erw [Permute__Neg.of.Le (by grind)]
          simp [EqPermute]
        ·
          apply SEqPermute.ndarray
  else
    have h : s.length = 0 := by omega
    match s with
    | [] =>
      unfold NDArray.T
      simp
      unfold NDArray.transpose
      simp
      apply SEqCast.of.Eq
      rfl


-- created on 2026-07-22
-- updated on 2026-12-23
