import Syntax.Order.Sup
import Mathlib.Topology.Order.MonotoneConvergence
import Def.Analysis.Real.Limits.Basic
import Theorem.Data.Set.Sets
import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {a : ℕ → ℝ}
-- given
  (hge : ∀ n, a n ≤ a (n + 1))
  (hM : ∃ M, ∀ n, a n ≤ M) :
-- imply
  lim[n → ∞] a n = sSup (Set.range a) := by
-- proof
  have hmono : Monotone a := monotone_nat_of_le_succ hge
  obtain ⟨M, hM⟩ := hM
  have hbdd : (sup[i] a i < ∞) :=
    ⟨M, fun z hz => by
      obtain ⟨n, rfl⟩ := hz
      exact hM n⟩
  have ht := tendsto_atTop_ciSup hmono hbdd
  rw [← sSup_range] at ht
  exact ht


-- created on 2020-05-20
-- updated on 2026-10-26
