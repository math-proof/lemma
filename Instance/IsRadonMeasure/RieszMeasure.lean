module
public import Class.v1.Atlas.DifferentialAnalysis.code.MeasuresAndSigmaAlgebras
@[expose] public section
open scoped ENNReal CompactlySupported
open RealRMK


namespace MeasuresAndSigmaAlgebras

section

variable {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] (Λ : C_c(X, ℝ) →ₚ[ℝ] ℝ)

/-- The Riesz-Markov-Kakutani measure associated with a positive linear functional
on `C_c(X, ℝ)` is a Radon measure. -/
instance rieszMeasure_isRadonMeasure : IsRadonMeasure (rieszMeasure Λ) :=
  ⟨⟩

end

end MeasuresAndSigmaAlgebras
