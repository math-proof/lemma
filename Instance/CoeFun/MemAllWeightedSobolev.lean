module
public import Def.v1.Atlas.DifferentialAnalysis.code.SobolevEmbedding.Part5
public import Theorem.Real.Atlas.v1.DifferentialAnalysis.code.SobolevEmbedding
public import Theorem.Real.Atlas.v1.DifferentialAnalysis.code.WeightedSobolevSchwartz
public import Def.v1.Atlas.DifferentialAnalysis.code.WeightedSobolevSchwartz
public import Instance.v1.Atlas.DifferentialAnalysis.code.CompactSobolevEmbedding
public import Structure.SchwartzWeightedSobolev.MemAllWeightedSobolev.FunctionEuclideanSpaceRealFin_Complex.WeightedSobolevSpace.All_EqToFunS
@[expose] public section


namespace SchwartzWeightedSobolev

/-- Coercion that lets an element of `MemAllWeightedSobolev n` be applied as
a function `EuclideanSpace ℝ (Fin n) → ℂ`. -/
instance {n : ℕ} : CoeFun (MemAllWeightedSobolev n)
    (fun _ => EuclideanSpace ℝ (Fin n) → ℂ) :=
  ⟨MemAllWeightedSobolev.toFun⟩

end SchwartzWeightedSobolev
