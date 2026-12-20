import Lemma.Tensor.Eq.is.All_EqGetS
import Lemma.Tensor.EqGetStack
import Lemma.Tensor.GetMaskedFill.eq.MaskedFillGet.of.GtLength_2
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.MaskedFill.eq.Stack_MaskedFillGet.of.GtLength_2)
- [fin](?lemma=Tensor.MaskedFill.eq.Stack_MaskedFillGet.of.GtLength_2.fin)
-/
@[path, fin]
private lemma main
  [Zero α]
-- given
  (h : s.length ≥ 2)
  (X : Tensor α (n :: s))
  (d : ℤ)
  (c : ℤ → ℤ → Bool) :
-- imply
  X.masked_fill d c = [i < n] (X[i].masked_fill d c) := by
-- proof
  simp [GetElem.getElem]
  apply Eq.of.All_EqGetS.fin
  intro i
  have hlen : (n :: s).length > 2 := by
    simp only [List.length_cons]
    exact Nat.lt_succ_of_le h
  erw [GetMaskedFill.eq.MaskedFillGet.of.GtLength_2.fin hlen]
  exact (EqGetStack.fin (f := fun j : Fin n =>
    (X.get ⟨j.val, j.isLt⟩).masked_fill d c) i).symm

@[path]
private lemma ndarray
  [Zero α]
-- given
  (h : s.length ≥ 2)
  (X : NDArray α (n :: s))
  (d : ℤ)
  (c : ℤ → ℤ → Bool) :
-- imply
  X.masked_fill d c = [i : n] (X[i].masked_fill d c) := by
-- proof
  apply Eq.of.All_EqGetS.ndarray
  intro i
  have hlen : (n :: s).length > 2 := by
    simp only [List.length_cons]
    exact Nat.lt_succ_of_le h
  erw [EqGetStack.ndarray (f := fun j : Fin n => X[j].masked_fill d c) i]
  exact GetMaskedFill.eq.MaskedFillGet.of.GtLength_2.ndarray hlen X d c i


-- created on 2026-07-29
-- updated on 2026-12-20
