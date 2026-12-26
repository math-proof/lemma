module
public import Structure.v1.Atlas.DifferentialAnalysis.code.SobolevEmbedding.Part2
@[expose] public section


namespace SobolevEmbedding

/-- Treat a weak Sobolev space element as the underlying function `ℝ^n → ℂ`. -/
instance {n m : ℕ} : CoeFun (SobolevSpaceWeak n m) (fun _ => EuclideanSpace ℝ (Fin n) → ℂ) :=
  ⟨SobolevSpaceWeak.toFun⟩

end SobolevEmbedding
