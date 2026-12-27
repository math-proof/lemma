/-
Authors: Adam Kiezun, Muse Spark 1.3, Codex
-/

module
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Set.Piecewise
public import Mathlib.Topology.Sequences
public import Theorem.Analysis.ODE.MaximalSolution
public import Structure.ODE.MaximalSolutionWanted.OdeMaximalSolutionOn.IsOpen.OrdConnected.All_In.All_HasDerivAt
@[expose] public section
open Filter Function Metric Set
open scoped NNReal Topology


namespace ODE.MaximalSolutionWanted

structure OdeMaximalCandidate
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set (ℝ × E)) (f : ℝ × E → E) (t₀ : ℝ) (x₀ : E) where
  I : Set ℝ
  x : ℝ → E
  solution : OdeMaximalSolutionOn U f I x
  mem_domain : t₀ ∈ I
  initial : x t₀ = x₀

end ODE.MaximalSolutionWanted
