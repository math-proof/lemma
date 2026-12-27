import Def.LinearAlgebra.Matrix.Permutation
import Theorem.Data.Set.Sets
import Initialize.Tactic.Attr.Basic
import Lemma.Nat.Delta.eq.Ite


@[path]
private lemma main
  {n : ℕ}
  {w : Fin n → Fin n → Matrix (Fin n) (Fin n) ℂ}
  {i j : Fin n}
-- given
  (h : ∀ i j, w i j = swapMatrix i j) :
-- imply
  w i j * w i j = 1 := by
-- proof
  have mul : ∀ (i j : Fin n) (M : Matrix (Fin n) (Fin n) ℂ), swapMatrix i j * M = Matrix.of fun a b => M (Equiv.swap i j a) b := by
    intro i j M
    ext a b
    simp only [Matrix.mul_apply, swapMatrix, Matrix.of_apply]
    simp only [Nat.Delta.eq.Ite, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq_of_mem Finset.univ (Equiv.swap i j a)
      (fun j_1 => M j_1 b) (Finset.mem_univ _)]
  rw [h i j, mul]
  ext a b
  simp only [Matrix.of_apply, swapMatrix, Equiv.swap_apply_self, Matrix.one_apply]
  by_cases hab : a = b <;> simp [hab]


-- created on 2020-08-24
