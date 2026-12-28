module
public import Instance.v1.Atlas.DifferentialAnalysis.code.TestFunctions
public import Theorem.Real.Atlas.v1.DifferentialAnalysis.code.TestFunctions
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Def.v1.Atlas.DifferentialAnalysis.code.SobolevEmbedding.Part2
public import Structure.SobolevEmbedding.SobolevSpaceWeak.FunctionEuclideanSpaceRealFin_Complex.MemLpFun_IteratedFDerivReal_ToFun_2Volume
@[expose] public section


namespace SobolevEmbedding

/-- Treat a weak Sobolev space element as the underlying function `ℝ^n → ℂ`. -/
instance {n m : ℕ} : CoeFun (SobolevSpaceWeak n m) (fun _ => EuclideanSpace ℝ (Fin n) → ℂ) :=
  ⟨SobolevSpaceWeak.toFun⟩

end SobolevEmbedding
