module
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.HighDimensionalStatistics.code.Chapter1.Def_1_2
open MeasureTheory Real


/--
[IsSubGaussian.integrable](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter1/Def_1_2.lean)
-/
@[path]
private lemma main
  [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ}
  {σ : ℝ}
-- given
  (h : IsSubGaussian X σ μ) :
-- imply
  Integrable X μ :=
-- proof
  h.1

/--
[IsSubGaussian.mean_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter1/Def_1_2.lean)
-/
@[path]
private lemma mean_zero
  [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ}
  {σ : ℝ}
-- given
  (h : IsSubGaussian X σ μ) :
-- imply
  ∫ ω, X ω ∂μ = 0 :=
-- proof
  h.2.1

/--
[IsSubGaussian.exp_integrable](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter1/Def_1_2.lean)
-/
@[path]
private lemma exp_integrable
  [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ}
  {σ s : ℝ}
-- given
  (h : IsSubGaussian X σ μ) :
-- imply
  Integrable (fun ω => Real.exp (s * X ω)) μ :=
-- proof
  h.2.2.1 s

/--
[IsSubGaussian.mgf_bound](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter1/Def_1_2.lean)
-/
@[path]
private lemma mgf_bound
  [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ}
  {σ s : ℝ}
-- given
  (h : IsSubGaussian X σ μ) :
-- imply
  ∫ ω, Real.exp (s * X ω) ∂μ ≤ Real.exp (σ * s ^ (2 : ℕ) / 2) :=
-- proof
  h.2.2.2 s

public abbrev IsSubGaussian.integrable
  [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ}
  {σ : ℝ}
  (h : IsSubGaussian X σ μ) :=
  h.1

public abbrev IsSubGaussian.mean_zero
  [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ}
  {σ : ℝ}
  (h : IsSubGaussian X σ μ) :=
  h.2.1

public abbrev IsSubGaussian.exp_integrable
  [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ}
  {σ : ℝ}
  (s : ℝ)
  (h : IsSubGaussian X σ μ) :=
  h.2.2.1 s

public abbrev IsSubGaussian.mgf_bound
  [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ}
  {σ : ℝ}
  (s : ℝ)
  (h : IsSubGaussian X σ μ) :=
  h.2.2.2 s


-- created on 2026-10-23
-- updated on 2026-12-12
