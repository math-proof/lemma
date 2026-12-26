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
  {a b d : ℝ}
  {f : ℝ → ℝ} :
-- imply
  ∫ x : ℝ in a..b, f x = ∫ x : ℝ in (a - d)..(b - d), f (x + d) := by
-- proof
  simp


-- created on 2020-06-05
-- updated on 2026-10-26
