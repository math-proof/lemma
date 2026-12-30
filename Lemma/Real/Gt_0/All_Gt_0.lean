import Def.Algebra.ContinuedFractions.Continuant
open Continuant


@[path]
private lemma main
  {x : ℕ → ℝ}
-- given
  (h : ∀ i, x i > 0)
  (m : ℕ) :
-- imply
  H x m > 0 := by
-- proof
  refine ((?_ : ∀ m, 0 < H x m ∧ 0 < H x (m + 1)) m).left
  intro m
  induction m with
  | zero => exact ⟨by simp [H], by simpa [H] using h 0⟩
  | succ m ih =>
    exact ⟨ih.2, show 0 < H x (m + 1) * x (m + 1) + H x m from add_pos (mul_pos ih.2 (h (m + 1))) ih.1⟩


-- created on 2026-10-07
