module
public import Structure.Data.Tensor.Defs
@[expose] public section


def Tensor.map₂ (f : α → β → γ) (X : Tensor α s) (Y : Tensor β s) : Tensor γ s :=
  ⟨X.data.map₂ f Y.data⟩

/-- Apply a binary function to corresponding entries of two tensors with the same shape. -/
def Torch.Tensor.map₂ {α β γ : Type _} {s : List Nat} (f : α → β → γ)
    (X : Torch.Tensor α s) (Y : Torch.Tensor β s) : Torch.Tensor γ s :=
  ⟨fun i => f (X.data i) (Y.data i)⟩
