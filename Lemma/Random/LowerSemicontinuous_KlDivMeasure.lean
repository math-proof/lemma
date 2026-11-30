module
public import Initialize.Tactic.Attr.Basic
public import Lemma.Random.KlDiv.eq.F
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Semicontinuity.Basic
open BoundedContinuousFunction ENNReal InformationTheory MeasureTheory Random Real
public section


@[path]
private lemma main
  [TopologicalSpace α] [PolishSpace α] [MeasurableSpace α] [BorelSpace α]
  {μ : Measure α} [IsProbabilityMeasure μ] :
-- imply
  LowerSemicontinuous fun ν : ProbabilityMeasure α => klDiv (ν : Measure α) μ := by
-- proof
  have hI : (fun ν : ProbabilityMeasure α => klDiv (ν : Measure α) μ) =
      (fun ν : ProbabilityMeasure α => ⨆ f : BoundedContinuousFunction α ℝ, ENNReal.ofReal
        (∫ x, f x ∂(ν : Measure α) - log (∫ x, exp (f x) ∂μ))) := by
    ext ν
    exact KlDiv.eq.F
  rw [hI]
  refine lowerSemicontinuous_iSup fun f => ?_
  exact (continuous_ofReal.comp
    ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).sub
      continuous_const)).lowerSemicontinuous


-- created on 2026-11-02
-- updated on 2026-11-29
