import Lemma.Tensor.StackIte.eq.Fun
open Tensor


/-- The two-block stack is the concatenation of its two input functions. -/
@[path]
private lemma two
  {a b : ℕ}
-- given
  (f : Fin a → α)
  (g : Fin b → α) :
-- imply
  (fun i : Fin (a + b) => if h : i.val < a then f ⟨i.val, h⟩ else g ⟨i.val - a, by omega⟩) = Fin.append f g := by
-- proof
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  ·
    simp [Fin.append_left]
  ·
    simp [Fin.append_right]


-- created on 2021-12-30
-- updated on 2026-12-27
