import Lemma.Tensor.EqGetStack
open Tensor


@[path]
private lemma main
-- given
  (h : n = m)
  (f : ℕ → Tensor α s)
  (i : Fin m) :
-- imply
  have : i < n := h ▸ i.isLt
  ([i < n] f i)[i] = f i := by
-- proof
  let j : Fin n := ⟨i, h ▸ i.isLt⟩
  have := EqGetStack.fun.fin f j
  simp at this
  have h_j : j = i.val := rfl
  simp [j] at this
  simp [GetElem.getElem]
  erw [this]

@[path]
private lemma ndarray
-- given
  (h : n = m)
  (f : ℕ → NDArray α s)
  (i : Fin m) :
-- imply
  have : i < n := h ▸ i.isLt
  ([i : n] f i)[i] = f i := by
-- proof
  subst h
  exact EqGetStack.ndarray_fun f i


-- created on 2025-05-23
-- updated on 2026-12-14
