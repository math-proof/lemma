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
open MeasureTheory


@[path, comm]
private lemma main
  {n : ℕ}
  {f : Fin n → ℝ → ℝ}
  {a b : ℝ}
-- given
  (h : ∀ k : Fin n, f k ∈ ℒ¹ a b) :
-- imply
  ∫ x : ℝ in a..b, ∑ k : Fin n, f k x = ∑ k : Fin n, ∫ x : ℝ in a..b, f k x :=
-- proof
  intervalIntegral.integral_finsetSum fun k _ => h k


-- created on 2023-04-04
