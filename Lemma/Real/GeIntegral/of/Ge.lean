import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.Vector.Basic
import Mathlib.Topology.UniformSpace.UniformEmbedding
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Lemma.Vector.Zero.eq.Replicate
import Lemma.Tensor.Eq.is.EqDataS
import Instance.Data.Tensor.Tensor
import Def.MeasureTheory.Integral.IntervalIntegral.Integrals.Part4
import Instance.FiniteDimensional.Real.TensorReal


@[path]
private lemma main
  {a b : ℝ}
  {f g : ℝ → ℝ}
-- given
  (h₀ : a ≤ b)
  (h₁ : f ∈ ℒ¹ a b)
  (h₂ : g ∈ ℒ¹ a b)
  (h₃ : f ≥ g) :
-- imply
  ∫ x : ℝ in a..b, f x ≥ ∫ x : ℝ in a..b, g x :=
-- proof
  intervalIntegral.integral_mono h₀ h₂ h₁ h₃


-- created on 2020-05-20
