module
public import Def.Analysis.CStarAlgebra.KaplanskyDensity.Part6
@[expose] public section


/-- The `(1,2)` corner map `SOT(H ⊕ H) → SOT(H)`. -/
noncomputable def Analysis.CStarAlgebra.KaplanskyDensityWanted.kapGamma.{u}
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : WithLp 2 (H × H) →Lₚₜ[ℂ] WithLp 2 (H × H)) :
    H →Lₚₜ[ℂ] H :=
  kapOfBounded (kapFst ∘L toBounded P ∘L kapInr)
