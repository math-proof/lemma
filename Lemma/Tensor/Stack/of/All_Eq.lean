import Lemma.Tensor.Eq.is.All_EqGetS
import Lemma.Tensor.EqGetStack
open Tensor


@[path]
private lemma fin
  {n : ℕ}
  {f g : (Fin n) → Tensor α s}
-- given
  (h : ∀ i : Fin n, f i = g i) :
-- imply
  [i < n] f i = [i < n] g i := by
-- proof
  apply Eq.of.All_EqGetS
  intro i
  simp [GetElem.getElem]
  repeat erw [EqGetStack.fin]
  apply h i

@[path]
private lemma ndarray_fin
  {n : ℕ}
  {f g : (Fin n) → NDArray α s}
-- given
  (h : ∀ i : Fin n, f i = g i) :
-- imply
  [i : n] f i = [i : n] g i := by
-- proof
  apply Eq.of.All_EqGetS.ndarray
  intro i
  repeat erw [EqGetStack.ndarray]
  apply h i

@[path]
private lemma main
  {n : ℕ}
  {f g : ℕ → Tensor α s}
-- given
  (h : ∀ i : Fin n, f i = g i) :
-- imply
  [i < n] f i = [i < n] g i :=
-- proof
  fin h

@[path]
private lemma ndarray
  {n : ℕ}
  {f g : ℕ → NDArray α s}
-- given
  (h : ∀ i : Fin n, f i = g i) :
-- imply
  [i : n] f i = [i : n] g i :=
-- proof
  ndarray_fin h


-- created on 2019-01-08
-- updated on 2026-12-20
