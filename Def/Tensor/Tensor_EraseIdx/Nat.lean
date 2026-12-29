module
public import Structure.Data.Tensor.Defs
public import Def.FunctionFinProd.FunctionFinProdEraseIdx.Nat
public import Def.ListNat.SimeqSize_FinProd
@[expose] public section


/--
[torch.sum](https://docs.pytorch.org/docs/stable/generated/torch.sum.html)
use (X.sum d).keepdim to keep the dimension
-/
def Tensor.sum [Add α] [Zero α] (X : Tensor α s) (d : ℕ := s.length - 1) : Tensor α (s.eraseIdx d) :=
  ⟨cast (by simp; grind) ((X.data.splitAt d).map fun x => (x.splitAt 1).sum).flatten⟩

/--
[torch.sum](https://docs.pytorch.org/docs/stable/generated/torch.sum.html)
-/
def NDArray.sum [Add α] [Zero α] (X : NDArray α s) (d : ℕ := s.length - 1) : NDArray α (s.eraseIdx d) :=
  ⟨X.data.sumAxis d⟩

/-- Sum along one axis, defaulting to the last axis. Beyond the last axis,
use a singleton sum (`x + 0`) to match the other tensor implementations. -/
def Torch.Tensor.sum {α : Type _} {s : List Nat} [Add α] [Zero α]
    (X : Torch.Tensor α s) (d : Nat := s.length - 1) : Torch.Tensor α (s.eraseIdx d) :=
  ⟨(X.data ∘ s.equivFin.symm).sumAxis d ∘ (s.eraseIdx d).equivFin⟩
