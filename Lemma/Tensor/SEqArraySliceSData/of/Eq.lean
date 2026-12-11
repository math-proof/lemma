import Notation.Logic.SEq
import Structure.Data.Tensor.Defs


@[path]
private lemma main
  {A : Tensor α s}
  {B : Tensor α s'}
-- given
  (h : A ≃ B)
  (i n : ℕ) :
-- imply
  A.data.array_slice i n ≃ B.data.array_slice i n := by
-- proof
  simp [SEq] at h ⊢
  let ⟨h_s, h⟩ := h
  let ⟨A_data⟩ := A
  let ⟨B_data⟩ := B
  aesop

@[path]
private lemma ndarray
  {A : NDArray α s}
  {B : NDArray α s'}
-- given
  (h : Function.SEq A.data B.data)
  (i n : ℕ) :
-- imply
  Function.SEq (Function.array_slice A.data i n) (Function.array_slice B.data i n) := by
-- proof
  have h_slice {a b : ℕ} (h_ab : a = b)
    {u : Fin a → α} {v : Fin b → α} (h : u ≍ v) (i n : ℕ) :
    Function.SEq (Function.array_slice u i n) (Function.array_slice v i n) := by
    cases h_ab
    exact ⟨rfl, heq_of_eq (congrArg (fun w => Function.array_slice w i n) (eq_of_heq h))⟩
  exact h_slice h.left h.right i n


-- created on 2025-06-29
-- updated on 2026-12-11
