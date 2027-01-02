module
public import Theorem.Data.List.Mul.Part3
public import Def.ListNat.SimeqSize_FinProd
@[expose] public section


/--
[torch.mul](https://docs.pytorch.org/docs/stable/generated/torch.mul.html) extension for heterogeneous tensor multiplication `A.mul B`.

Shapes are right-aligned and combined with per-axis `lcm`. Data is the
pointwise product after wrapping each axis (`List.wrapFlat`).
-/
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


/-- [torch.mul](https://docs.pytorch.org/docs/stable/generated/torch.mul.html) extension for heterogeneous NDArray multiplication, indexed directly by flat `Fin` data. -/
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

open Tensor in


/-- [torch.mul](https://docs.pytorch.org/docs/stable/generated/torch.mul.html) extended to
right-aligned axes with LCM lengths and cyclic indexing on Torch coordinates. -/
def Torch.Tensor.mul {α : Type _} {s s' : List ℕ} [Mul α]
  (A : Torch.Tensor α s) (B : Torch.Tensor α s') : Torch.Tensor α (List.mul_shape s s') :=
  ⟨fun j =>
    let t := List.mul_shape s s'
    let i := t.equivFin j
    have h := Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)
    let n := s.length ⊔ s'.length
    let a := (s.equivFin.symm ⟨List.wrapFlat (s.pad1 n) t i.val, wrapFlat_lt_src s s' i.val h⟩)
    let b := (s'.equivFin.symm ⟨List.wrapFlat (s'.pad1 n) t i.val, wrapFlat_lt_src' s s' i.val h⟩)
    A.data a * B.data b⟩
