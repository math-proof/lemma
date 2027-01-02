module
public import Def.Tensor.Tensor.Function
public import Def.Tensor.Tensor.Tensor.Function_Function
public import Def.FunctionFin_Tensor.Tensor_Cons
public import Def.ListNat.ListNat.ListNat
public import Structure.Torch.Tensor.FunctionSize
public import Def.ListNat.SimeqSize_FinProd
public import Def.Data.Vector.Basic.Part2
public import Lemma.List.ProdSet__Mul_Get.eq.MulProd_Mul_Prod.of.GtLength
@[expose] public section
open Tensor List


/-- Repeat the slice along axis `d` a total of `n` times, e.g. `[a, b]` becomes `[a, b, a, b]` for `n = 2`. -/
def Tensor.repeat (X : Tensor α s) (d : Fin s.length) (n : ℕ) : Tensor α (s.set d (n * s[d])) :=
  ⟨cast (by simp [ProdSet__Mul_Get.eq.MulProd_Mul_Prod.of.GtLength d.isLt]) ((X.data.splitAt d).map (·.repeat n)).flatten⟩

/-- The `NDArray` counterpart of `Tensor.repeat`, acting directly on flat function data. -/
def NDArray.repeat (X : NDArray α s) (d : Fin s.length) (n : ℕ) : NDArray α (s.set d (n * s[d])) :=
  have hprod : (s.set d (n * s[d])).prod =
      (s.take d).prod * (n * (s.drop d).prod) :=
    ProdSet__Mul_Get.eq.MulProd_Mul_Prod.of.GtLength d.isLt n
  ⟨cast (congrArg (fun k => Fin k → α) hprod.symm)
    (Function.flatten fun i => Function.repeat (Function.splitAt X.data d i) n)⟩

/-- Repeat each block starting at axis `d` a total of `n` times. -/
def Torch.Tensor.repeat {α : Type _} {s : List Nat} (X : Torch.Tensor α s)
    (d : Fin s.length) (n : Nat) : Torch.Tensor α (s.set d (n * s[d])) :=
  let v := X.data ∘ s.equivFin.symm
  let h := ProdSet__Mul_Get.eq.MulProd_Mul_Prod.of.GtLength d.isLt n
  ⟨((v.splitAt d).map (·.repeat n)).flatten ∘ Fin.cast h ∘ (s.set d (n * s[d])).equivFin⟩

/--
[numpy.resize](https://numpy.org/doc/stable/reference/generated/numpy.resize.html)
The closest PyTorch API is the `torch.Tensor` method
[`resize_`](https://docs.pytorch.org/docs/stable/generated/torch.Tensor.resize_.html);
there is no top-level `torch.resize`.
-/
def Tensor.resize [Zero α] (X : Tensor α s) (d : Fin s.length) (n : ℕ) : Tensor α (s.set d n) :=
  ⟨cast (congrArg (List.Vector α) (MulProd_Mul_Prod.eq.ProdSet.of.GtLength d.isLt n)) ((X.data.splitAt d).map (·.resize (n * (s.drop d.succ).prod))).flatten⟩

/-- [resize_](https://docs.pytorch.org/docs/stable/generated/torch.Tensor.resize_.html) counterpart with the same axis resize as `Tensor.resize`, indexed by `Fin`. -/
def NDArray.resize [Zero α] (X : NDArray α s) (d : Fin s.length) (n : ℕ) : NDArray α (s.set d n) :=
  let r := n * (s.drop d.succ).prod
  have h_prod := MulProd_Mul_Prod.eq.ProdSet.of.GtLength d.isLt n
  ⟨cast (congrArg (fun k => Fin k → α) h_prod)
    (Function.flatten fun i => Function.resize (Function.splitAt X.data d i) r)⟩

/-- Axis variant of [resize_](https://docs.pytorch.org/docs/stable/generated/torch.Tensor.resize_.html)
for Torch tensors. Repeat whole blocks and zero-fill the remainder. -/
def Torch.Tensor.resize {α : Type _} {s : List ℕ} [Zero α] (X : Torch.Tensor α s)
  (d : Fin s.length) (n : ℕ) : Torch.Tensor α (s.set d n) :=
  let v := X.data ∘ s.equivFin.symm
  let r := n * (s.drop d.succ).prod
  have h := MulProd_Mul_Prod.eq.ProdSet.of.GtLength d.isLt n
  ⟨((v.splitAt d).map (·.resize r)).flatten ∘ Fin.cast h.symm ∘ (s.set d n).equivFin⟩
