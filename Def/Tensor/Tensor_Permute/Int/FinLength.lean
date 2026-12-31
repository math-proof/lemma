module
public import Def.Tensor.Tensor_Append_Rotate_SubMin_Length_1.Nat
public import Def.Tensor.Tensor
public import Def.FunctionFinProd.FunctionFinProdPermute.Int.FinLength
@[expose] public section
open Bool Nat Int List Lean Tensor


/--
[torch.permute](https://docs.pytorch.org/docs/stable/generated/torch.permute.html)
-/
def Tensor.permute (X : Tensor α s) (i : Fin s.length) (d : ℤ) : Tensor α (s.permute i d) :=
  match d with
  | .ofNat d =>
    match d with
    | 0 =>
      cast (by simp [EqPermute]) X
    | d + 1 =>
      if h : i.val = 0 then
        have := Permute.eq.AppendRotateTake___Drop.of.EqVal_0 h d.succ
        cast (by simp_all) (X.permuteHead (d + 2))
      else
        have := ProdPermute.eq.MulProd_ProdAppend i d.succ
        ⟨cast (by simp_all) ((X.data.splitAt i).map fun data => ((⟨data⟩ : Tensor α (s.drop i)).permuteHead (d + 2)).data).flatten⟩
  | .negSucc d =>
    if h : i.val = s.length - 1 then
      have := Permute.eq.AppendTake_Sub_Add_1Rotate_SubMin_Length.EqVal_SubLength_1 h d.succ
      cast (by simp_all [NegSucc.eq.NegAdd_1]) (X.permuteTail (d + 2))
    else
      have h1 := ProdPermute__Neg.eq.MulProd_ProdDrop i d.succ
      have h2 : (d + 2) ⊓ (↑i + 1) - 1 = (d + 1) ⊓ ↑i := by omega
      ⟨cast (by simp_all [NegSucc.eq.NegCoeAdd_1]) ((⟨X.data.splitAt (i + 1)⟩ : Tensor (List.Vector α (s.drop (i + 1)).prod) (s.take (i + 1))).permuteTail (d + 2)).data.flatten⟩

/-- The `NDArray` counterpart of `Tensor.permute`, acting directly on flat function data. -/
def NDArray.permute (X : NDArray α s) (i : Fin s.length) (d : ℤ) : NDArray α (s.permute i d) :=
  match d with
  | .ofNat d =>
    match d with
    | 0 =>
      cast (by simp [EqPermute]) X
    | d + 1 =>
      if h : i.val = 0 then
        have := Permute.eq.AppendRotateTake___Drop.of.EqVal_0 h d.succ
        cast (by simp_all) (X.permuteHead (d + 2))
      else
        have := ProdPermute.eq.MulProd_ProdAppend i d.succ
        ⟨cast (by simp_all) ((X.data.splitAt i).map fun data =>
          let row : NDArray α (s.drop i) := ⟨data⟩
          (row.permuteHead (d + 2)).data).flatten⟩
  | .negSucc d =>
    if h : i.val = s.length - 1 then
      have := Permute.eq.AppendTake_Sub_Add_1Rotate_SubMin_Length.EqVal_SubLength_1 h d.succ
      cast (by simp_all [NegSucc.eq.NegAdd_1]) (X.permuteTail (d + 2))
    else
      have h1 := ProdPermute__Neg.eq.MulProd_ProdDrop i d.succ
      have h2 : (d + 2) ⊓ (↑i + 1) - 1 = (d + 1) ⊓ ↑i := by omega
      let rows : NDArray (Fin (s.drop (i + 1)).prod → α) (s.take (i + 1)) :=
        ⟨X.data.splitAt (i + 1)⟩
      ⟨cast (by simp_all [NegSucc.eq.NegCoeAdd_1])
        (rows.permuteTail (d + 2)).data.flatten⟩

/-- Move axis `i` by signed offset `d` using row-major indexing. -/
def Torch.Tensor.permute {α : Type _} {s : List Nat} (X : Torch.Tensor α s) (i : Fin s.length) (d : Int) :
    Torch.Tensor α (s.permute i d) :=
  ⟨(X.data ∘ s.equivFin.symm).permute i d ∘ (s.permute i d).equivFin⟩
