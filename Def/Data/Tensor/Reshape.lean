module

public import Def.Data.Tensor.Defs.Part4
public import Def.Data.Vector.Basic.Part2
public import Lemma.Nat.EqMulDiv.of.Dvd

@[expose] public section
open Tensor Nat


/--
[torch.reshape](https://docs.pytorch.org/docs/stable/generated/torch.reshape.html)
-/
def Tensor.reshape (X : Tensor α s) (s' : List ℕ) (h : s.prod ∣ s'.prod) : Tensor α s' :=
  ⟨cast (by rw [EqMulDiv.of.Dvd h]) (X.data.repeat (s'.prod / s.prod))⟩

/-- Same reshape as `Tensor.reshape`, indexed by `Fin`. -/
def NDArray.reshape (X : NDArray α s) (s' : List ℕ) (h : s.prod ∣ s'.prod) : NDArray α s' :=
  let Xt : Tensor α s := ⟨List.Vector.ofFn X.data⟩
  ⟨fun i => (Xt.reshape s' h).data.get i⟩

