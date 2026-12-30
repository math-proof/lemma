module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.GibonacciNumber
open MetaMathlibExt
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[gibonacci_zero_one_eq_fib](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/GibonacciNumber.lean)
-/
@[path]
private lemma main
  {n : ℕ} :
-- imply
  gibonacciNumber 0 1 n = (Nat.fib n : ℤ) := by
-- proof
  have h : ∀ m : ℕ, gibonacciNumber 0 1 m = (Nat.fib m : ℤ) ∧
    gibonacciNumber 0 1 (m + 1) = (Nat.fib (m + 1) : ℤ) := by
    intro m
    induction m with
    | zero => simp [gibonacciNumber, Nat.fib_zero, Nat.fib_one]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have hindex : n + 1 + 1 = n + 2 := rfl
      rw [hindex]
      simp only [gibonacciNumber, Nat.fib_add_two, Nat.cast_add, ih.1, ih.2, add_comm]
  exact (h n).1


-- created on 2026-10-20
-- updated on 2026-12-30