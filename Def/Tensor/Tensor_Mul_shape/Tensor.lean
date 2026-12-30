module
public import Theorem.Data.List.Mul.Part3
@[expose] public section


/--
Heterogeneous tensor multiplication `A.mul B`.

Shapes are right-aligned and combined with per-axis `lcm`. Data is the
pointwise product after wrapping each axis (`List.wrapFlat`).
-/
@[expose]
def Tensor.mul [Mul α] (A : Tensor α s) (B : Tensor α s') :
    Tensor α (List.mul_shape s s') :=
  if h : (List.mul_shape s s').prod = 0 then
    ⟨cast (congrArg (List.Vector α) h.symm) List.Vector.nil⟩
  else
    ⟨List.Vector.ofFn fun i =>
      A.data.get ⟨List.wrapFlat (s.pad1 (s.length ⊔ s'.length)) (List.mul_shape s s') i.val,
        wrapFlat_lt_src s s' i.val h⟩ *
      B.data.get ⟨List.wrapFlat (s'.pad1 (s.length ⊔ s'.length)) (List.mul_shape s s') i.val,
        wrapFlat_lt_src' s s' i.val h⟩⟩

open Tensor in
/-- Heterogeneous NDArray multiplication, indexed directly by flat `Fin` data. -/
@[expose]
def NDArray.mul [Mul α] (A : NDArray α s) (B : NDArray α s') :
    NDArray α (List.mul_shape s s') :=
  ⟨fun i =>
    if h : (List.mul_shape s s').prod = 0 then
      Fin.elim0 (Fin.cast h i)
    else
      A.data ⟨List.wrapFlat (s.pad1 (s.length ⊔ s'.length)) (List.mul_shape s s') i.val,
        wrapFlat_lt_src s s' i.val h⟩ *
      B.data ⟨List.wrapFlat (s'.pad1 (s.length ⊔ s'.length)) (List.mul_shape s s') i.val,
        wrapFlat_lt_src' s s' i.val h⟩⟩
