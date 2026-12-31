import Lemma.Fin.MulSum.eq.Sum_Mul
import Lemma.Tensor.EqSelectKeepdim
import Lemma.Tensor.Keepdim.eq.Cast.of.LeLength
import Lemma.Tensor.SelectMul.eq.MulSelectS
import Lemma.Tensor.SEqSum.of.LeLength
import Lemma.Tensor.Sum.eq.Sum_Select.of.GtLength
open Bool Fin List Nat Tensor


@[path]
private lemma main
  [NonUnitalNonAssocSemiring α]
-- given
  (X : Tensor α s)
  (A : Tensor α (s.eraseIdx d)) :
-- imply
  (X * A.keepdim).sum d = X.sum d * A := by
-- proof
  if h : d < s.length then
    repeat rw [Sum.eq.Sum_Select.of.GtLength (by omega)]
    rw [MulSum.eq.Sum_Mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [SelectMul.eq.MulSelectS]
    apply Mul.of.Eq.left
    apply EqSelectKeepdim (d := ⟨d, h⟩)
  else
    have h := Ge.of.NotLt h
    have h_s := (EqEraseIdx.of.LeLength h).symm
    rw [Sum.eq.Cast.of.LeLength (by omega)]
    conv_rhs => rw [Sum.eq.Cast.of.LeLength (by omega)]
    apply EqCast.of.SEq.Eq h_s
    apply SEqMulS.of.SEq.SEq
    ·
      apply SEq_Cast.of.Eq h_s
    ·
      rw [Keepdim.eq.Cast.of.LeLength h]
      apply SEqCast.of.Eq h_s.symm

@[path]
private lemma ndarray
  [NonUnitalNonAssocSemiring α]
-- given
  (X : NDArray α s)
  (A : NDArray α (s.eraseIdx d)) :
-- imply
  (X * A.keepdim).sum d = X.sum d * A := by
-- proof
  if h : d < s.length then
    repeat rw [Sum.eq.Sum_Select.of.GtLength.ndarray (by omega)]
    let f (k : Fin s[d]) : NDArray α (s.eraseIdx d) := X.select ⟨d, h⟩ k
    have hdist : (∑ k, f k) * A = ∑ k, f k * A := by
      apply ndarray_data_injective
      funext j
      let g : NDArray α (s.eraseIdx d) →+ (Fin (s.eraseIdx d).prod → α) :=
        { toFun := NDArray.data
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      have h1 := congrFun (map_sum g f Finset.univ) j
      have h2 := congrFun (map_sum g (fun k => f k * A) Finset.univ) j
      calc
        _ = g (∑ k, f k) j * g A j := rfl
        _ = (∑ k, g (f k) j) * g A j := by
          rw [h1]
          simp only [Finset.sum_apply]
        _ = ∑ k, g (f k) j * g A j := Finset.sum_mul _ _ _
        _ = ∑ k, g (f k * A) j := by
          apply Finset.sum_congr rfl
          intro k _
          rfl
        _ = (∑ k, f k * A).data j := by
          show ∑ k, g (f k * A) j = g (∑ k, f k * A) j
          rw [h2]
          simp only [Finset.sum_apply]
    refine Eq.trans ?_ hdist.symm
    apply Finset.sum_congr rfl
    intro i _
    rw [SelectMul.eq.MulSelectS.ndarray]
    apply Mul.of.Eq.left
    apply EqSelectKeepdim.ndarray (d := ⟨d, h⟩)
  else
    have h := Ge.of.NotLt h
    have h_s := (EqEraseIdx.of.LeLength h).symm
    rw [Sum.eq.Cast.of.LeLength.ndarray (by omega)]
    conv_rhs => rw [Sum.eq.Cast.of.LeLength.ndarray (by omega)]
    apply EqCast.of.SEq.Eq h_s
    apply SEq.of.SEqDataS.Eq.ndarray h_s
    apply SEqMulS.of.SEq.SEq.ndarray
    ·
      apply SEqDataS.of.SEq.ndarray
      apply SEq_Cast.of.Eq h_s
    ·
      rw [Keepdim.eq.Cast.of.LeLength.ndarray h]
      apply SEqDataS.of.SEq.ndarray
      apply SEqCast.of.Eq h_s.symm


-- created on 2025-12-04
-- updated on 2026-12-31
