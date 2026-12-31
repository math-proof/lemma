module
public import Structure.Torch.Tensor.FunctionSize
public import Def.ListNat.SimeqSize_FinProd
public import Def.Tensor.Tensor.Function
public import Def.Tensor.Tensor.Tensor.Function_Function
public import Def.FunctionFin_Tensor.Tensor_Cons
public import Def.ListNat.ListNat.ListNat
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
  ⟨fun i =>
    if h0 : s.prod = 0 then
      have h0' : s'.prod = 0 := zero_dvd_iff.mp (h0 ▸ h)
      Fin.elim0 (Fin.cast h0' i)
    else
      X.data ⟨i.val % s.prod, Nat.mod_lt _ (Nat.pos_of_ne_zero h0)⟩⟩

/-- Reshape row-major data, repeating the original entries when the shape grows. -/
def Torch.Tensor.reshape {α : Type _} {s : List Nat} (X : Torch.Tensor α s)
    (t : List Nat) (h : s.prod ∣ t.prod) : Torch.Tensor α t :=
  let v := X.data ∘ s.equivFin.symm
  ⟨v.repeat (t.prod / s.prod) ∘ Fin.cast (Nat.div_mul_cancel h).symm ∘ t.equivFin⟩
