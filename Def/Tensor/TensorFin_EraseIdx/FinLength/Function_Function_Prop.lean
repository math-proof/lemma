module
public import Structure.Torch.Tensor.FunctionSize
public import Def.ListNat.SimeqSize_FinProd
public import Def.Data.Vector.Functions
public import Lemma.List.NeProdTake.NeProd_0
public import Lemma.List.NeProdDrop.NeProd_0
public import Def.Tensor.FunctionFinHeadD_1Tensor_Tail
public import Def.Tensor.Tensor.Function
public import Def.Tensor.Tensor.Tensor.Function_Function
public import Def.FunctionFin_Tensor.Tensor_Cons
public import Lemma.Nat.Lt_Sub.of.LtAdd
public import Lemma.List.NeProdTail_0.NeProd_0
public import Lemma.List.EraseIdx.eq.Cons_EraseIdxTail.of.GtLengthTail
public import Lemma.List.ProdTake_1.eq.Get_0.GtLength_0
@[expose] public section
open List Tensor Nat


/--
Reduces the tensor along `d` by returning the indices of the minimum/maximum values.
Analogous to `Tensor.aminmax` but returns indices.
-/
def Tensor.argAminmax [NeZero s.prod] (X : Tensor α s) (r : α → α → Prop) [DecidableRel r] (d : Fin s.length) : Tensor (Fin s[d]) (s.eraseIdx d) :=
  match h : d with
  | ⟨0, h_dim⟩ =>
    have : NeZero (s.take 1).prod := ⟨NeProdTake.NeProd_0 (NeZero.ne s.prod) 1⟩
    ⟨cast (by
        subst h
        simp only [ProdTake_1.eq.Get_0.GtLength_0 h_dim, List.eraseIdx_zero, List.drop_one]
        rfl) ((X.data.splitAt 1).argAminmax r)⟩
  | ⟨d + 1, h_dim⟩ =>
    have h_lt : d < s.tail.length := by
      simp only [List.length_tail]
      apply Lt_Sub.of.LtAdd h_dim
    have : NeZero s.tail.prod := ⟨NeProdTail_0.NeProd_0 (NeZero.ne s.prod)⟩
    cast
      (by
        subst h
        simp only [EraseIdx.eq.Cons_EraseIdxTail.of.GtLengthTail h_lt 1]
        congr 2
        exact List.getElem_tail h_lt)
      (Tensor.OfVector (X.toVector.map (·.argAminmax r ⟨d, h_lt⟩)))

/-- Same index reduction as `Tensor.argAminmax`, using `NDArray.toVector` / `NDArray.OfVector`. -/
def NDArray.argAminmax [NeZero s.prod] (X : NDArray α s) (r : α → α → Prop) [DecidableRel r] (d : Fin s.length) : NDArray (Fin s[d]) (s.eraseIdx d) :=
  match h : d with
  | ⟨0, h_dim⟩ =>
    have : NeZero (s.take 1).prod := ⟨NeProdTake.NeProd_0 (NeZero.ne s.prod) 1⟩
    ⟨fun q =>
      Fin.cast (ProdTake_1.eq.Get_0.GtLength_0 h_dim)
        (((X.data.splitAt 1).argAminmax r) (Fin.cast (by simp only [List.eraseIdx_zero, List.drop_one]) q))⟩
  | ⟨d + 1, h_dim⟩ =>
    have h_lt : d < s.tail.length := by
      simp only [List.length_tail]
      apply Lt_Sub.of.LtAdd h_dim
    have : NeZero s.tail.prod := ⟨NeProdTail_0.NeProd_0 (NeZero.ne s.prod)⟩
    cast
      (by
        subst h
        simp only [EraseIdx.eq.Cons_EraseIdxTail.of.GtLengthTail h_lt 1]
        congr 2
        exact List.getElem_tail h_lt)
      (NDArray.OfVector (fun i => (X.toVector i).argAminmax r ⟨d, h_lt⟩))

/-- Return the selected index along axis `d` using the same comparison as `aminmax`. -/
def Torch.Tensor.argAminmax {α : Type _} {s : List Nat} [NeZero s.prod]
    (X : Torch.Tensor α s) (r : α → α → Prop) [DecidableRel r]
    (d : Fin s.length) : Torch.Tensor (Fin s[d]) (s.eraseIdx d) :=
  have : NeZero ((s.drop d).take 1).prod :=
    ⟨NeProdTake.NeProd_0 (NeProdDrop.NeProd_0 (NeZero.ne s.prod) d) 1⟩
  let v := X.data ∘ s.equivFin.symm
  let y := ((v.splitAt d).map fun x => (x.splitAt 1).argAminmax r).flatten
  have h : ((s.drop d).take 1).prod = s[d] := by
    rw [List.drop_eq_getElem_cons d.isLt]
    simp
  ⟨Fin.cast h ∘ y ∘ Fin.cast (by simp; grind) ∘ (s.eraseIdx d).equivFin⟩
