module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Theorem.Analysis.Complex.Wiman.MaximumTermAttained


public section

open Filter Set Complex


/-- The `n`-th Wiman term is bounded above by the majorant. -/
theorem bddAbove_range_wimanTerm
  {f : ℂ → ℂ}
  {r : ℝ}
  (hf : Differentiable ℂ f) :
  BddAbove (range (wimanTerm f r)) := by
  refine ⟨wimanMajorant f r, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact wimanTerm_le_wimanMajorant (f := f) (r := r) (n := n) hf

/-- Every Wiman term is at most the maximum term. -/
theorem wimanTerm_le_wimanMaximumTerm
  {f : ℂ → ℂ}
  {r : ℝ}
  {n : ℕ}
  (hf : Differentiable ℂ f) :
  wimanTerm f r n ≤ wimanMaximumTerm f r := by
  rw [wimanMaximumTerm]
  exact le_csSup (bddAbove_range_wimanTerm (f := f) (r := r) hf) ⟨n, rfl⟩

/-- The maximum term is bounded by `a` iff every term is. -/
theorem wimanMaximumTerm_le_iff
  {f : ℂ → ℂ}
  {r a : ℝ}
  (hf : Differentiable ℂ f) :
  wimanMaximumTerm f r ≤ a ↔ ∀ n : ℕ, wimanTerm f r n ≤ a := by
  constructor
  · intro h n
    exact (wimanTerm_le_wimanMaximumTerm (f := f) (r := r) (n := n) hf).trans h
  · intro h
    rw [wimanMaximumTerm]
    refine csSup_le (range_nonempty _) ?_
    rintro _ ⟨n, rfl⟩
    exact h n

/-- Some index attains the Wiman maximum term. -/
theorem exists_wimanTerm_eq_wimanMaximumTerm
  {f : ℂ → ℂ}
  {r : ℝ}
  (hf : Differentiable ℂ f) :
  ∃ n : ℕ, wimanTerm f r n = wimanMaximumTerm f r := by
  if hzero : ∀ n : ℕ, wimanTerm f r n = 0 then
    refine ⟨0, (wimanTerm_le_wimanMaximumTerm (f := f) (r := r) (n := 0) hf).antisymm ?_⟩
    apply (wimanMaximumTerm_le_iff (f := f) (r := r) (a := wimanTerm f r 0) hf).2
    intro n
    rw [hzero n, hzero 0]
  else
    push Not at hzero
    obtain ⟨n₀, hn₀⟩ := hzero
    have hn₀pos : 0 < wimanTerm f r n₀ :=
      lt_of_le_of_ne (wimanTerm_nonneg (f := f) (r := r) (n := n₀)) (Ne.symm hn₀)
    have htail_cocompact :
      ∀ᶠ n in cocompact ℕ, wimanTerm f r n ≤ wimanTerm f r n₀ := by
      rw [Filter.cocompact_eq_cofinite]
      exact ((summable_wimanTerm (f := f) (r := r) hf).tendsto_cofinite_zero.eventually_lt_const
        hn₀pos).mono fun _ hn ↦ hn.le
    have hcontinuous : Continuous (wimanTerm f r) :=
      continuous_of_discreteTopology
    obtain ⟨n, hn⟩ := hcontinuous.exists_forall_ge' n₀ htail_cocompact
    refine ⟨n, (wimanTerm_le_wimanMaximumTerm (f := f) (r := r) (n := n) hf).antisymm ?_⟩
    exact (wimanMaximumTerm_le_iff (f := f) (r := r) (a := wimanTerm f r n) hf).2 hn


-- created on 2026-12-06
