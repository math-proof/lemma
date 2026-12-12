import Mathlib.MeasureTheory.Measure.Real
import Initialize.Tactic.Attr.Basic
open MeasureTheory


@[path]
private lemma main
  [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Nonempty Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ}
  {t : ℝ}
-- given
  (h₀ : 1 > μ.real {ω | X ω ≤ t}) :
-- imply
  t < Finset.univ.sup' Finset.univ_nonempty X := by
-- proof
  by_contra hc
  rw [Set.eq_univ_of_forall (s := {ω | X ω ≤ t}) fun ω => (Finset.le_sup' X (Finset.mem_univ ω)).trans (not_lt.mp hc), probReal_univ] at h₀
  exact lt_irrefl _ h₀


-- created on 2026-09-26
-- updated on 2026-12-11
