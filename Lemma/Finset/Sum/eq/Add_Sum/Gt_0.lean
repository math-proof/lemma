import Syntax.Elab.Tactic.Denote
import Theorem.Data.Set.Sets
import Lemma.Nat.EqAddSub.of.Ge
import Lemma.Nat.Add.is.Eq
import Lemma.Nat.Add
open Nat


@[path]
private lemma main
  {n : ℕ}
  {x : ℕ → ℝ}
-- given
  (h : n > 0) :
-- imply
  ∑ i ∈ range n, x i = x 0 + ∑ i ∈ Finset.Ico 1 n, x i := by
-- proof
  -- Split the sum into the first term and the rest
  denote h₁ : n' = n - 1
  have h₂ : n = n' + 1 := by
    simp [h₁]
    simp [EqAddSub.of.Ge (by linarith [h] : n ≥ 1)]
  rw [h₂]
  rw [Finset.sum_range_succ']
  rw [Add.comm]
  apply Add.of.Eq.left
  rw [Finset.sum_Ico_eq_sum_range]
  simp [Add.comm]


-- created on 2025-04-06
-- updated on 2026-12-30
