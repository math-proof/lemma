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
import Mathlib.MeasureTheory.Integral.Bochner.Basic
open MeasureTheory


@[path]
private lemma main
  {f g : ℝ → ℝ}
-- given
  (h : ∀ x : ℝ, f x = g x) :
-- imply
  ∫ x : ℝ, f x = ∫ x : ℝ, g x :=
-- proof
  integral_congr_ae (ae_of_all volume h)


-- created on 2020-05-17
