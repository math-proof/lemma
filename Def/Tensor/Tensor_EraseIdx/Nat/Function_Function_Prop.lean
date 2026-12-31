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
public import Lemma.List.EqEraseIdx.LeLength
@[expose] public section
open List Tensor Nat


/--
Reduces the tensor along `d` by taking the minimum/maximum value.
[aminmax](https://pytorch.org/docs/stable/generated/torch.Tensor.aminmax.html)
-/
def Tensor.aminmax [NeZero s.prod] (X : Tensor α s) (r : α → α → Prop) [DecidableRel r] (d : ℕ := s.length - 1) : Tensor α (s.eraseIdx d) :=
  if h_dim : d < s.length then
    match h : d with
    | 0 =>
      have : NeZero (s.take 1).prod := ⟨NeProdTake.NeProd_0 (NeZero.ne s.prod) 1⟩
      ⟨cast (by simp only [List.eraseIdx_zero, List.drop_one]) ((X.data.splitAt 1).aminmax r)⟩
    | d + 1 =>
      have h_lt : d < s.tail.length := by
        simp only [List.length_tail]
        apply Lt_Sub.of.LtAdd h_dim
      have : NeZero s.tail.prod := ⟨NeProdTail_0.NeProd_0 (NeZero.ne s.prod)⟩
      cast
        (by simp_all only [EraseIdx.eq.Cons_EraseIdxTail.of.GtLengthTail h_lt 1])
        (Tensor.OfVector (X.toVector.map (·.aminmax r d)))
  else
    cast (by simp only [not_lt] at h_dim; rw [EqEraseIdx.of.LeLength h_dim]) X

/-- Same reduction as `Tensor.aminmax`, using `NDArray.toVector` / `NDArray.OfVector`. -/
def NDArray.aminmax [NeZero s.prod] (X : NDArray α s) (r : α → α → Prop) [DecidableRel r] (d : ℕ := s.length - 1) : NDArray α (s.eraseIdx d) :=
  if h_dim : d < s.length then
    match h : d with
    | 0 =>
      have : NeZero (s.take 1).prod := ⟨NeProdTake.NeProd_0 (NeZero.ne s.prod) 1⟩
      ⟨fun q => ((X.data.splitAt 1).aminmax r) (Fin.cast (by simp only [List.eraseIdx_zero, List.drop_one]) q)⟩
    | d + 1 =>
      have h_lt : d < s.tail.length := by
        simp only [List.length_tail]
        apply Lt_Sub.of.LtAdd h_dim
      have : NeZero s.tail.prod := ⟨NeProdTail_0.NeProd_0 (NeZero.ne s.prod)⟩
      cast
        (by simp_all only [EraseIdx.eq.Cons_EraseIdxTail.of.GtLengthTail h_lt 1])
        (NDArray.OfVector (fun i => (X.toVector i).aminmax r d))
  else
    cast (by simp only [not_lt] at h_dim; rw [EqEraseIdx.of.LeLength h_dim]) X

/-- Reduce axis `d` using `r` to compare entries. The default is the last axis. -/
def Torch.Tensor.aminmax {α : Type _} {s : List Nat} [NeZero s.prod]
    (X : Torch.Tensor α s) (r : α → α → Prop) [DecidableRel r]
    (d : Nat := s.length - 1) : Torch.Tensor α (s.eraseIdx d) :=
  have : NeZero ((s.drop d).take 1).prod :=
    ⟨NeProdTake.NeProd_0 (NeProdDrop.NeProd_0 (NeZero.ne s.prod) d) 1⟩
  let v := X.data ∘ s.equivFin.symm
  let y := ((v.splitAt d).map fun x => (x.splitAt 1).aminmax r).flatten
  ⟨y ∘ Fin.cast (by simp; grind) ∘ (s.eraseIdx d).equivFin⟩
