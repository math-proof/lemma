import Lemma.Tensor.GetSliceStack.as.Stack_UFnAdd.of.Eq
open Tensor


@[path]
private lemma main
  {n m a b : ℕ}
-- given
  (h : (⟨a, b, 1⟩ : Slice).length n = (⟨a, b, 1⟩ : Slice).length m)
  (f : ℕ → Tensor α s) :
-- imply
  ([i < n] f i)[a:b] ≃ ([i < m] f i)[a:b] :=
-- proof
  (GetSliceStack.as.Stack_UFnAdd.of.Eq rfl f).trans (GetSliceStack.as.Stack_UFnAdd.of.Eq h.symm f).symm

@[path]
private lemma ndarray
  {n m a b : ℕ}
-- given
  (h : (⟨a, b, 1⟩ : Slice).length n = (⟨a, b, 1⟩ : Slice).length m)
  (f : ℕ → NDArray α s) :
-- imply
  ([i : n] f i)[a:b] ≃ ([i : m] f i)[a:b] :=
-- proof
  (GetSliceStack.as.Stack_UFnAdd.of.Eq.ndarray rfl f).trans (GetSliceStack.as.Stack_UFnAdd.of.Eq.ndarray h.symm f).symm


-- created on 2026-08-20
-- updated on 2026-12-20
