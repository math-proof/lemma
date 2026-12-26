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
  {f : ℕ → ℝ → ℝ}
  {n : ℕ}
  {a b : ℝ}
-- given
  (h : ∀ x ∈ Finset.range n, IntervalIntegrable (f x) MeasureTheory.volume a b) :
-- imply
  ∑ x ∈ Finset.range n, ∫ y : ℝ in a..b, f x y
    = ∫ y : ℝ in a..b, ∑ x ∈ Finset.range n, f x y := by
-- proof
  exact (intervalIntegral.integral_finsetSum h).symm


-- created on 2023-03-27
-- updated on 2026-10-26
