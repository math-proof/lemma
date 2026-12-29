module
public import Structure.Torch.Tensor.FunctionSize
@[expose] public section


/-- Apply a function to every entry. -/
def Torch.Tensor.map {α β : Type _} {s : List Nat} (f : α → β) (X : Torch.Tensor α s) :
    Torch.Tensor β s :=
  ⟨fun i => f (X.data i)⟩
