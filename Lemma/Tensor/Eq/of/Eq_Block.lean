import Lemma.Tensor.ExpAdd_MulInfty.eq.Mul_Stack_Bool.rect
open Tensor


/--
py: `Ξ = [[0, 1], [1, 0]]` (block matrix, zeros on the `h × h` and `(n-h) × (n-h)` diagonal blocks,
ones elsewhere) gives `exp(a + (Ξ - 1) * ∞) ≈ Ξ * exp(a)` (hyperreal masked exponential).
Here `Ξ i j = 0` if `i < h ↔ j < h`, else `1`.
-/
@[path]
private lemma main
  {n h : ℕ}
  {Ξ : Tensor ℝ* [n, n]}
-- given
  (h_Ξ : Ξ = [i < n] [j < n] (Bool.toNat (decide ¬(i.val < h ↔ j.val < h))))
  (a : Tensor ℝ [n, n]) :
-- imply
  let a : Tensor ℝ* [n, n] := a
  Exp.exp (a + (Ξ - 1) * ∞) ≈ Ξ * Exp.exp a := by
-- proof
  intro a'
  subst h_Ξ
  rw [mul_comm]
  apply ExpAdd_MulInfty.eq.Mul_Stack_Bool.rect (fun (i : Fin n) (j : Fin n) => decide ¬(i.val < h ↔ j.val < h)) a

@[path]
private lemma ndarray
  {n h : ℕ}
  {Ξ : NDArray ℝ* [n, n]}
-- given
  (h_Ξ : Ξ = [i : n] [j : n] (Bool.toNat (decide ¬(i.val < h ↔ j.val < h))))
  (a : NDArray ℝ [n, n]) :
-- imply
  let a : NDArray ℝ* [n, n] := a
  Exp.exp (a + (Ξ - 1) * ∞) ≈ Ξ * Exp.exp a := by
-- proof
  intro a'
  subst h_Ξ
  rw [mul_comm]
  apply ExpAdd_MulInfty.eq.Mul_Stack_Bool.rect.ndarray (fun (i : Fin n) (j : Fin n) => decide ¬(i.val < h ↔ j.val < h)) a

@[path]
private lemma double_integer_embedding
  [NeZero (h : ℕ)]
  {m i : ℕ}
  {x : ℕ → Fin (m + m) → ℝ}
  {p q : ℕ → Fin m → ℝ}
-- given
  (h_x : ∀ i, x i = p (i / h % h) ++ q (i % h)) :
-- imply
  x (i + h * h) = x i := by
-- proof
  rw [h_x, h_x, Nat.add_mul_div_right _ _ (NeZero.pos h), Nat.add_mod_right, Nat.add_mul_mod_self_right]


-- created on 2022-02-18
-- updated on 2026-12-24
