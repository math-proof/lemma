module
public import Structure.Data.Tensor.Defs
@[expose] public section


def Tensor.map (f : α → β) (X : Tensor α s) : Tensor β s :=
  ⟨X.data.map f⟩

def NDArray.map (f : α → β) (X : NDArray α s) : NDArray β s :=
  ⟨fun i => f (X.data i)⟩

/-- Apply a function to every entry. -/
def Torch.Tensor.map {α β : Type _} {s : List Nat} (f : α → β) (X : Torch.Tensor α s) :
    Torch.Tensor β s :=
  ⟨fun i => f (X.data i)⟩
