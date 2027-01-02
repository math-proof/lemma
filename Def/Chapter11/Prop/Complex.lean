module
public import Mathlib.Analysis.Distribution.TemperedDistribution
@[expose] public section


namespace Chapter11

open scoped SchwartzMap FourierTransform Laplacian BigOperators Pointwise in
open MeasureTheory TemperedDistribution Filter ContinuousLinearMap in
/-- A tempered distribution has compact support if it is annihilated by every
Schwartz function vanishing on some fixed compact set. -/
def HasCompactDistribSupport {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [BorelSpace E] [SecondCountableTopology E]
    [FiniteDimensional ℝ E] [(MeasureTheory.volume : Measure E).HasTemperateGrowth]
    (u : 𝓢'(E, ℂ)) : Prop :=
  ∃ K : Set E, IsCompact K ∧
    ∀ φ : 𝓢(E, ℂ), (∀ x ∈ K, φ x = 0) → u φ = 0

end Chapter11
