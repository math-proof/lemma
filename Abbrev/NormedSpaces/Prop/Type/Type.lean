module
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
@[expose] public section


namespace NormedSpaces

/-- A `𝕜`-normed space `V` is a Banach space iff it is complete. -/
abbrev IsBanachSpace (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    (V : Type*) [NormedAddCommGroup V] [NormedSpace 𝕜 V] : Prop := CompleteSpace V

end NormedSpaces
