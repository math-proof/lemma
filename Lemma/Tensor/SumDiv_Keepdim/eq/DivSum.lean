import Lemma.Vector.DivSum.eq.Sum_Div.All_Eq_AddDivS.All_EqDiv0
import Lemma.Tensor.DivAdd.eq.AddDivS
import Lemma.Tensor.EqDiv0_0
import Lemma.Tensor.EqSelectKeepdim
import Lemma.Tensor.Keepdim.eq.Cast.of.LeLength
import Lemma.Tensor.SEqDivS.of.SEq.SEq
import Lemma.Tensor.SelectDiv.eq.DivSelectS
import Lemma.Tensor.SEqSum.of.LeLength
import Lemma.Tensor.Sum.eq.Sum_Select.of.GtLength
open Bool Fin List Nat Tensor Vector


@[path]
private lemma main
  [DivisionSemiring α]
-- given
  (X : Tensor α s)
  (A : Tensor α (s.eraseIdx d)) :
-- imply
  (X / A.keepdim).sum d = X.sum d / A := by
-- proof
  if h : d < s.length then
    repeat rw [Sum.eq.Sum_Select.of.GtLength (by omega)]
    let f (k : Fin s[d]) : Tensor α (s.eraseIdx d) := X.select ⟨d, h⟩ k
    have h_all := DivSum.eq.Sum_Div.All_Eq_AddDivS.All_EqDiv0
      (n := s[d]) (N := Tensor α (s.eraseIdx d))
      Tensor.EqDiv0_0 DivAdd.eq.AddDivS (a := f) (x := A)
    refine Eq.trans ?_ h_all.symm
    apply Finset.sum_congr rfl
    intro i _
    rw [SelectDiv.eq.DivSelectS]
    apply Div.of.Eq.left
    apply EqSelectKeepdim (d := ⟨d, h⟩)
  else
    have h := Ge.of.NotLt h
    have h_s := (EqEraseIdx.of.LeLength h).symm
    rw [Sum.eq.Cast.of.LeLength (by omega)]
    conv_rhs => rw [Sum.eq.Cast.of.LeLength (by omega)]
    apply EqCast.of.SEq.Eq h_s
    apply SEqDivS.of.SEq.SEq
    ·
      apply SEq_Cast.of.Eq h_s
    ·
      rw [Keepdim.eq.Cast.of.LeLength h]
      apply SEqCast.of.Eq h_s.symm

@[path]
private lemma ndarray
  [DivisionSemiring α]
-- given
  (X : NDArray α s)
  (A : NDArray α (s.eraseIdx d)) :
-- imply
  (X / A.keepdim).sum d = X.sum d / A := by
-- proof
  if h : d < s.length then
    repeat rw [Sum.eq.Sum_Select.of.GtLength.ndarray (by omega)]
    let f (k : Fin s[d]) : NDArray α (s.eraseIdx d) := X.select ⟨d, h⟩ k
    have h_all := DivSum.eq.Sum_Div.All_Eq_AddDivS.All_EqDiv0
      (n := s[d]) (N := NDArray α (s.eraseIdx d))
      Tensor.EqDiv0_0.ndarray DivAdd.eq.AddDivS.ndarray (a := f) (x := A)
    refine Eq.trans ?_ h_all.symm
    apply Finset.sum_congr rfl
    intro i _
    rw [SelectDiv.eq.DivSelectS.ndarray]
    apply Div.of.Eq.left
    apply EqSelectKeepdim.ndarray (d := ⟨d, h⟩)
  else
    have h := Ge.of.NotLt h
    have h_s := (EqEraseIdx.of.LeLength h).symm
    rw [Sum.eq.Cast.of.LeLength.ndarray (by omega)]
    conv_rhs => rw [Sum.eq.Cast.of.LeLength.ndarray (by omega)]
    apply EqCast.of.SEq.Eq h_s
    apply SEq.of.SEqDataS.Eq.ndarray h_s
    apply SEqDivS.of.SEq.SEq.ndarray
    ·
      apply SEqDataS.of.SEq.ndarray
      apply SEq_Cast.of.Eq h_s
    ·
      rw [Keepdim.eq.Cast.of.LeLength.ndarray h]
      apply SEqDataS.of.SEq.ndarray
      apply SEqCast.of.Eq h_s.symm


-- created on 2026-08-15
-- updated on 2026-12-31
