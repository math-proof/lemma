import Lemma.Tensor.SEqPermutePermute__Neg.of.Add.eq.SubLength_1
import Lemma.Tensor.SEqPermutePermute__Neg.of.Add.lt.SubLength_1
import Lemma.Tensor.SEqPermutePermute__Neg.of.EqSubLength_1
import Lemma.Tensor.SEqPermutePermute__Neg.of.LtSubLength_1
import Lemma.Tensor.SEqPermuteS.of.SEq.Eq.Eq.GtLength
open Nat Tensor


@[path]
private lemma main
  {s : List ℕ}
-- given
  (h : s.length > i + d)
  (X : Tensor α s) :
-- imply
  (X.permute ⟨i + d, by linarith⟩ (-d)).permute ⟨i, by simp; omega⟩ d ≃ X := by
-- proof
  if h_d : d = 0 then
    subst h_d
    simp_all
    apply (SEqPermute (X.permute ⟨i, by grind⟩ 0) ⟨i, by simp; omega⟩).trans
    apply SEqPermute
  else
    have : NeZero d := ⟨h_d⟩
    if h_i : i = 0 then
      subst h_i
      simp at h
      if h_d : d = s.length - 1 then
        have := SEqPermutePermute__Neg.of.EqSubLength_1 h_d X
        simp at this
        symm
        apply this.symm.trans
        apply SEqPermuteS.of.SEq.Eq.Eq.GtLength
        repeat omega
        apply SEqPermuteS.of.SEq.Eq.Eq.GtLength _ _ (by rfl) (by rfl)
        simp
      else
        have h := Le_Sub_1.of.Lt h
        have h := Lt.of.Le.Ne h h_d
        have := SEqPermutePermute__Neg.of.LtSubLength_1 h X
        symm
        apply this.symm.trans
        apply SEqPermuteS.of.SEq.Eq.Eq.GtLength
        repeat rfl
        apply SEqPermuteS.of.SEq.Eq.Eq.GtLength _ _ (by rfl) (by rfl)
        simp
    else
      have : NeZero i := ⟨h_i⟩
      if h_d : i + d = s.length - 1 then
        apply SEqPermutePermute__Neg.of.Add.eq.SubLength_1 h_d
      else
        apply SEqPermutePermute__Neg.of.Add.lt.SubLength_1
        apply Lt.of.Le.Ne _ h_d
        apply Le_Sub_1.of.Lt h

@[path]
private lemma ndarray
  {s : List ℕ}
-- given
  (h : s.length > i + d)
  (X : NDArray α s) :
-- imply
  (X.permute ⟨i + d, by linarith⟩ (-d)).permute ⟨i, by simp; omega⟩ d ≃ X := by
-- proof
  if h_d : d = 0 then
    subst h_d
    simp_all
    apply (SEqPermute.ndarray (X.permute ⟨i, by grind⟩ 0) ⟨i, by simp; omega⟩).trans
    apply SEqPermute.ndarray
  else
    have : NeZero d := ⟨h_d⟩
    if h_i : i = 0 then
      subst h_i
      simp at h
      if h_d : d = s.length - 1 then
        have := SEqPermutePermute__Neg.of.EqSubLength_1.ndarray h_d X
        simp at this
        symm
        apply this.symm.trans
        apply SEqPermuteS.of.SEq.Eq.Eq.GtLength.ndarray
        repeat omega
        apply SEqPermuteS.of.SEq.Eq.Eq.GtLength.ndarray _ _ (by rfl) (by rfl)
        simp
      else
        have h := Le_Sub_1.of.Lt h
        have h := Lt.of.Le.Ne h h_d
        have := SEqPermutePermute__Neg.of.LtSubLength_1.ndarray h X
        symm
        apply this.symm.trans
        apply SEqPermuteS.of.SEq.Eq.Eq.GtLength.ndarray
        repeat rfl
        apply SEqPermuteS.of.SEq.Eq.Eq.GtLength.ndarray _ _ (by rfl) (by rfl)
        simp
    else
      have : NeZero i := ⟨h_i⟩
      if h_d : i + d = s.length - 1 then
        apply SEqPermutePermute__Neg.of.Add.eq.SubLength_1.ndarray h_d
      else
        apply SEqPermutePermute__Neg.of.Add.lt.SubLength_1.ndarray
        apply Lt.of.Le.Ne _ h_d
        apply Le_Sub_1.of.Lt h


-- created on 2025-10-26
-- updated on 2026-12-21
