import Mathlib.Probability.Independence.Basic
import Notation.Algebra.Power
import Initialize.Tactic.Attr.Basic
open ProbabilityTheory MeasureTheory


@[path]
private lemma main
  [MeasurableSpace Ω]
  {π : Measure Ω} [IsProbabilityMeasure π]
  {x : ℕ → Ω → ℝ}
  {n : ℕ}
-- given
  (h : x n ⟂ᵢ[π] fun (ω : Ω) (i : Fin n) ↦ x i ω) :
-- imply
  x n ⟂ᵢ[π] fun ω ↦ ∑ i : Fin n, (x i ω)² := by
-- proof
  have hg : Measurable (fun v : Fin n → ℝ ↦ ∑ i : Fin n, (v i)²) := by
    fun_prop
  have hcomp := h.comp measurable_id hg
  have heq : (fun v : Fin n → ℝ ↦ ∑ i : Fin n, (v i)²) ∘ (fun ω i ↦ x i ω) = fun ω ↦ ∑ i : Fin n, (x i ω)² := rfl
  rwa [heq] at hcomp


-- created on 2023-06-19
-- updated on 2026-12-10
