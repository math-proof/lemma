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


/--
attribute generated:
- [path](?lemma=Real.Integral.eq.Mul)
- [comm](?lemma=Real.Mul.eq.Integral)
-/
@[path, comm]
private lemma main
  {h : ℝ}
  {f : ℝ → ℝ} :
-- imply
  ∫ x : ℝ, h * f x = h * ∫ x : ℝ, f x :=
-- proof
  integral_const_mul h f


-- created on 2023-03-27
