module
public import Structure.Data.Tensor.Defs
public import Def.FunctionFinProd.FunctionFinProdRotate.Nat
public import Def.Data.Vector.Basic.Part2
public import Def.FunctionFin_Function.FunctionFin_Function
public import Def.ListNat.SimeqSize_FinProd
@[expose] public section
open Bool Nat Int List Lean Tensor


def Tensor.rotate (X : Tensor α s) (i : ℕ): Tensor α (s.rotate i) :=
  let k := i % s.length
  let data : List.Vector α (s.drop k ++ s.take k).prod := cast (by simp) (X.data.splitAt k).transpose.flatten
  ⟨cast (by rw [Eq.symm (Rotate.eq.AppendDrop__Take s i)]) data⟩

/-- The `NDArray` counterpart of `Tensor.rotate`, acting directly on flat function data. -/
def NDArray.rotate (X : NDArray α s) (i : ℕ) : NDArray α (s.rotate i) :=
  let k := i % s.length
  let data : Fin (s.drop k ++ s.take k).prod → α :=
    cast (by simp) (X.data.splitAt k).transpose.flatten
  ⟨cast (by rw [Eq.symm (Rotate.eq.AppendDrop__Take s i)]) data⟩

/-- Rotate the axes left by `i` positions using row-major indexing. -/
def Torch.Tensor.rotate {α : Type _} {s : List Nat} (X : Torch.Tensor α s) (i : ℕ) :
    Torch.Tensor α (s.rotate i) :=
  ⟨(X.data ∘ s.equivFin.symm).rotate i ∘ (s.rotate i).equivFin⟩
