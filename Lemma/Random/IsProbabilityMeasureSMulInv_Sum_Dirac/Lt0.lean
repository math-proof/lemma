module
public import Initialize.Tactic.Attr.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Instance.GetElem.FunctionFin.Nat.Type.Fun_Lt
open Finset MeasureTheory
open scoped ENNReal


@[path]
private lemma main
  [MeasurableSpace α]
  {n : ℕ} {ω : Fin n → α}
-- given
  (h₀ : n > 0) :
-- imply
  IsProbabilityMeasure ((n : ENNReal)⁻¹ • ∑ i : Fin n, Measure.dirac ω[i]) := by
-- proof
  constructor
  simp only [Measure.smul_apply, smul_eq_mul]
  have hsum : (∑ i : Fin n, Measure.dirac ω[i]) Set.univ = n := by
    rw [Measure.coe_finsetSum]
    simp [Finset.sum_const, Finset.card_univ]
  rw [hsum]
  exact ENNReal.inv_mul_cancel (by simpa using h₀.ne') (by simp)


-- created on 2026-11-02
-- updated on 2026-12-11
