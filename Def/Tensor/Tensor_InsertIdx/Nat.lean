module
public import Def.Tensor.Tensor.DvdProdS.ListNat
public import Lemma.List.ProdInsertIdx.eq.Prod
@[expose] public section
open List


/-- Insert a singleton axis at position `d`. -/
def Torch.Tensor.unsqueeze {α : Type _} {s : List Nat} (X : Torch.Tensor α s)
    (d : Nat) : Torch.Tensor α (s.insertIdx d 1) :=
  X.reshape (s.insertIdx d 1) (by simp [ProdInsertIdx.eq.Prod s d])
