import Lemma.Bool.SEq.is.SEqCast.of.Eq
import Lemma.Tensor.Keepdim.eq.Cast.of.LeLength
import Lemma.Tensor.Keepdim.as.RepeatUnsqueeze
import Lemma.Tensor.RepeatExp.eq.ExpRepeat
import Lemma.Tensor.SEqExpS.of.SEq
import Lemma.Tensor.UnsqueezeExp.eq.ExpUnsqueeze
open Bool Exp List Nat Tensor


/--
attribute generated:
- [path](?lemma=Tensor.KeepdimExp.eq.ExpKeepdim)
- [comm](?lemma=Tensor.ExpKeepdim.eq.KeepdimExp)
-/
@[path, comm]
private lemma main
  [Exp α]
  {s : List ℕ}
  {d : ℕ}
-- given
  (X : Tensor α (s.eraseIdx d)) :
-- imply
  (exp X).keepdim = exp X.keepdim := by
-- proof
  if h : s.length > d then
    simp [Keepdim.eq.Cast_RepeatUnsqueeze (d := ⟨d, h⟩)]
    have h_s := EqSetInsertIdxEraseIdx.of.GtLength h
    apply EqCast.of.SEq.Eq
    ·
      simp [h_s]
    ·
      rw [UnsqueezeExp.eq.ExpUnsqueeze]
      rw [RepeatExp.eq.ExpRepeat]
      apply SEqExpS.of.SEq
      apply SEq_Cast.of.SEq.Eq
      ·
        simp [h_s]
      ·
        rfl
  else
    have h := Le.of.NotGt h
    simp [Keepdim.eq.Cast.of.LeLength h]
    have h_s := EqEraseIdx.of.LeLength h
    apply EqCast.of.SEq.Eq
    ·
      rw [h_s]
    ·
      apply SEqExpS.of.SEq
      apply SEq_Cast.of.Eq h_s

@[path, comm]
private lemma ndarray
  [Exp α]
  {s : List ℕ}
  {d : ℕ}
-- given
  (X : NDArray α (s.eraseIdx d)) :
-- imply
  (exp X).keepdim = exp X.keepdim := by
-- proof
  if h : s.length > d then
    simp [Keepdim.eq.Cast_RepeatUnsqueeze.ndarray (d := ⟨d, h⟩)]
    have h_s := EqSetInsertIdxEraseIdx.of.GtLength h
    apply EqCast.of.SEq.Eq
    ·
      simp [h_s]
    ·
      rw [UnsqueezeExp.eq.ExpUnsqueeze.ndarray]
      rw [RepeatExp.eq.ExpRepeat.ndarray]
      apply SEqExpS.of.SEq.ndarray
      apply SEq_Cast.of.SEq.Eq
      ·
        simp [h_s]
      ·
        rfl
  else
    have h := Le.of.NotGt h
    simp [Keepdim.eq.Cast.of.LeLength.ndarray h]
    have h_s := EqEraseIdx.of.LeLength h
    apply EqCast.of.SEq.Eq
    ·
      rw [h_s]
    ·
      apply SEqExpS.of.SEq.ndarray
      apply SEq_Cast.of.Eq h_s


-- created on 2025-12-04
-- updated on 2026-12-17
