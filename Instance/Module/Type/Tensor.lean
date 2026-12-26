module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.Vector.Basic
public import Mathlib.Topology.UniformSpace.UniformEmbedding
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Lemma.Vector.Zero.eq.Replicate
public import Lemma.Tensor.Eq.is.EqDataS
public import Instance.Data.Tensor.Tensor
public import Def.MeasureTheory.Integral.IntervalIntegral.Integrals.Part2
public import Instance.SMul.Type.Tensor
@[expose] public section
open Tensor


/-- `Module α (Tensor α s)` instance using natural `AddCommMonoid` and direct `SMul`. -/
instance [Semiring α] : Module α (Tensor α s) where
  smul_zero := by
    intro r
    apply Eq.of.EqDataS
    ext i
    show ((0 : Tensor α s).data.map (r * ·)).get i = ((0 : Tensor α s).data).get i
    rw [List.Vector.get_map, Tensor.EqData0'0, Vector.Zero.eq.Replicate,
        List.Vector.get_replicate]
    apply mul_zero
  smul_add := by
    intro r x y
    apply Eq.of.EqDataS
    ext i
    show ((x.data.map₂ HAdd.hAdd y.data).map (r * ·)).get i =
      ((x.data.map (r * ·)).map₂ HAdd.hAdd (y.data.map (r * ·))).get i
    rw [List.Vector.get_map, List.Vector.get_map₂, List.Vector.get_map₂,
        List.Vector.get_map, List.Vector.get_map]
    apply left_distrib
  add_smul := by
    intro r s x
    apply Eq.of.EqDataS
    ext i
    show (x.data.map ((r + s) * ·)).get i =
      ((x.data.map (r * ·)).map₂ HAdd.hAdd (x.data.map (s * ·))).get i
    rw [List.Vector.get_map, List.Vector.get_map₂,
        List.Vector.get_map, List.Vector.get_map]
    apply add_mul
  mul_smul := by
    intro r s x
    apply Eq.of.EqDataS
    ext i
    show (x.data.map ((r * s) * ·)).get i =
      ((x.data.map (s * ·)).map (r * ·)).get i
    rw [List.Vector.get_map, List.Vector.get_map, List.Vector.get_map]
    apply mul_assoc
  one_smul := by
    intro x
    apply Eq.of.EqDataS
    ext i
    show (x.data.map (1 * ·)).get i = x.data.get i
    rw [List.Vector.get_map]
    apply one_mul
  zero_smul := by
    intro x
    apply Eq.of.EqDataS
    ext i
    show (x.data.map (0 * ·)).get i = ((0 : Tensor α s).data).get i
    rw [List.Vector.get_map, Tensor.EqData0'0, Vector.Zero.eq.Replicate,
        List.Vector.get_replicate]
    apply zero_mul
