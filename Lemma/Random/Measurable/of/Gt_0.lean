module
public import Initialize.Tactic.Attr.Basic
public import Lemma.Random.IsProbabilityMeasureSMulInv_Sum_Dirac.Lt0
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Module
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
open Finset MeasureTheory Random
open scoped ENNReal
public section


@[path]
private lemma main
  [MeasurableSpace α]
  {n : ℕ}
-- given
  (hn : 0 < n) :
-- imply
  Measurable (fun ω : Fin n → α =>
    (⟨(n : ENNReal)⁻¹ • ∑ i : Fin n, Measure.dirac (ω i),
      IsProbabilityMeasureSMulInv_Sum_Dirac.Lt0 hn⟩ : ProbabilityMeasure α)) := by
-- proof
  refine Measurable.subtype_mk ?_
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp only [Measure.smul_apply, smul_eq_mul, Measure.coe_finsetSum, Finset.sum_apply]
  refine Measurable.const_mul ?_ _
  exact Finset.measurable_fun_sum (f := fun i (ω : Fin n → α) => Measure.dirac (ω i) s)
    Finset.univ
    (fun i _ => Measurable.comp (Measure.measurable_coe hs)
      (Measurable.comp Measure.measurable_dirac (measurable_pi_apply i)))


-- created on 2026-11-02
-- updated on 2026-11-29
