import Initialize.Tactic.Attr.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Notation.Analysis.Real.Numbers
open MeasureTheory


@[path]
private lemma main
  [MeasurableSpace α]
  {μ : Measure α}
  {f : α → ℝ₊}
-- given
  (h_f : Measurable f)
  (h₀ : μ Set.univ > 0)
  (h : ∀ᵐ x ∂μ, f x > 0) :
-- imply
  0 < lintegral μ f := by
-- proof
  rw [lintegral_pos_iff_support h_f]
  have hsup : μ f.support = μ Set.univ := by
    apply measure_congr
    exact h.mono
      (q := fun x ↦ (x ∈ f.support) = (x ∈ (Set.univ : Set α)))
      fun _ hx ↦ by
        simp only [Function.mem_support, Set.mem_univ]
        exact eq_true hx.ne'
  simpa only [hsup] using h₀


-- created on 2026-09-12
-- updated on 2026-12-17
