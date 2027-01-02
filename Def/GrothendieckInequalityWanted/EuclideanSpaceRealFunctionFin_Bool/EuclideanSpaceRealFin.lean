module
public import Def.Analysis.NormedSpace.GrothendieckInequality.Part4
@[expose] public section


namespace FunctionalAnalysis.GrothendieckInequalityWanted

noncomputable def fullV {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d → Bool) := scaledVec (radEmbed X)

noncomputable def lowV {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d → Bool) :=
  scaledVec (fun ω => truncAt 8 (radEmbed X ω))

noncomputable def highV {d : ℕ} (X : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d → Bool) :=
  scaledVec (fun ω => radEmbed X ω - truncAt 8 (radEmbed X ω))

end FunctionalAnalysis.GrothendieckInequalityWanted
