module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
public import Lemma.Measure.IsFiniteMeasureOnCompacts_Comap.of.IsOpenEmbedding
open Topology MeasureTheory Measure
public section


@[path]
private lemma main
  [Group G] [TopologicalSpace G] [MeasurableSpace G] [MeasurableMul G] [BorelSpace G]
  [Group H] [TopologicalSpace H] [MeasurableSpace H] [MeasurableMul H] [BorelSpace H]
  {φ : G →* H}
-- given
  (hφ : IsOpenEmbedding φ)
  (μ : Measure H)
  [IsHaarMeasure μ] :
-- imply
  IsHaarMeasure (comap φ μ) := by
-- proof
  refine
    { toIsMulLeftInvariant := IsMulLeftInvariant.comap μ hφ.measurableEmbedding
      toIsFiniteMeasureOnCompacts := IsFiniteMeasureOnCompacts_Comap.of.IsOpenEmbedding hφ μ
      toIsOpenPosMeasure := IsOpenPosMeasure.comap μ hφ }


-- created on 2026-10-24
-- updated on 2026-11-29
