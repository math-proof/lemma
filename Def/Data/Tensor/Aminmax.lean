module
public import Instance.Data.Tensor.Tensor
public import Instance.Data.Vector.Functions
public import Lemma.Nat.Lt_Sub.of.LtAdd
public import Lemma.List.ProdTake_1.eq.Get_0.of.GtLength_0
public import Lemma.List.ProdTake.ne.Zero.of.NeProd_0
public import Lemma.List.ProdTail.ne.Zero.of.NeProd_0
public import Lemma.List.EraseIdx.eq.Cons_EraseIdxTail.of.GtLengthTail
public import Lemma.List.EqEraseIdx.of.LeLength
open List Tensor Nat


@[expose] public section

/--
Reduces the tensor along `dim` by taking the minimum/maximum value.
[aminmax](https://pytorch.org/docs/stable/generated/torch.Tensor.aminmax.html)
-/
def Tensor.aminmax [NeZero s.prod] (X : Tensor α s) (cmp : α → α → Prop) [DecidableRel cmp] (dim : ℕ := s.length - 1) : Tensor α (s.eraseIdx dim) :=
  if h_dim : dim < s.length then
    match h : dim with
    | 0 =>
      have : NeZero (s.take 1).prod := ⟨ProdTake.ne.Zero.of.NeProd_0 (NeZero.ne s.prod) 1⟩
      ⟨cast (by simp only [List.eraseIdx_zero, List.drop_one]) ((X.data.splitAt 1).aminmax cmp)⟩
    | dim + 1 =>
      have h_lt : dim < s.tail.length := by
        simp only [List.length_tail]
        apply Lt_Sub.of.LtAdd h_dim
      have : NeZero s.tail.prod := ⟨ProdTail.ne.Zero.of.NeProd_0 (NeZero.ne s.prod)⟩
      cast
        (by simp_all only [EraseIdx.eq.Cons_EraseIdxTail.of.GtLengthTail h_lt 1])
        (Tensor.OfVector (X.toVector.map (·.aminmax cmp dim)))
  else
    cast (by simp only [not_lt] at h_dim; rw [EqEraseIdx.of.LeLength h_dim]) X

/-- Same reduction as `Tensor.aminmax`, using `NDArray.toVector` / `NDArray.OfVector`. -/
def NDArray.aminmax [NeZero s.prod] (X : NDArray α s) (cmp : α → α → Prop) [DecidableRel cmp] (dim : ℕ := s.length - 1) : NDArray α (s.eraseIdx dim) :=
  if h_dim : dim < s.length then
    match h : dim with
    | 0 =>
      have : NeZero (s.take 1).prod := ⟨ProdTake.ne.Zero.of.NeProd_0 (NeZero.ne s.prod) 1⟩
      ⟨fun q => ((X.data.splitAt 1).aminmax cmp) (Fin.cast (by simp only [List.eraseIdx_zero, List.drop_one]) q)⟩
    | dim + 1 =>
      have h_lt : dim < s.tail.length := by
        simp only [List.length_tail]
        apply Lt_Sub.of.LtAdd h_dim
      have : NeZero s.tail.prod := ⟨ProdTail.ne.Zero.of.NeProd_0 (NeZero.ne s.prod)⟩
      cast
        (by simp_all only [EraseIdx.eq.Cons_EraseIdxTail.of.GtLengthTail h_lt 1])
        (NDArray.OfVector (fun i => (X.toVector i).aminmax cmp dim))
  else
    cast (by simp only [not_lt] at h_dim; rw [EqEraseIdx.of.LeLength h_dim]) X

/--
Reduces the tensor along `dim` by returning the indices of the minimum/maximum values.
Analogous to `Tensor.aminmax` but returns indices.
-/
def Tensor.argAminmax [NeZero s.prod] (X : Tensor α s) (cmp : α → α → Prop) [DecidableRel cmp] (dim : Fin s.length) : Tensor (Fin s[dim]) (s.eraseIdx dim) :=
  match h : dim with
  | ⟨0, h_dim⟩ =>
    have : NeZero (s.take 1).prod := ⟨ProdTake.ne.Zero.of.NeProd_0 (NeZero.ne s.prod) 1⟩
    ⟨cast (by
        subst h
        simp only [ProdTake_1.eq.Get_0.of.GtLength_0 h_dim, List.eraseIdx_zero, List.drop_one]
        rfl) ((X.data.splitAt 1).argAminmax cmp)⟩
  | ⟨dim + 1, h_dim⟩ =>
    have h_lt : dim < s.tail.length := by
      simp only [List.length_tail]
      apply Lt_Sub.of.LtAdd h_dim
    have : NeZero s.tail.prod := ⟨ProdTail.ne.Zero.of.NeProd_0 (NeZero.ne s.prod)⟩
    cast
      (by
        subst h
        simp only [EraseIdx.eq.Cons_EraseIdxTail.of.GtLengthTail h_lt 1]
        congr 2
        exact List.getElem_tail h_lt)
      (Tensor.OfVector (X.toVector.map (·.argAminmax cmp ⟨dim, h_lt⟩)))

/-- Same index reduction as `Tensor.argAminmax`, using `NDArray.toVector` / `NDArray.OfVector`. -/
def NDArray.argAminmax [NeZero s.prod] (X : NDArray α s) (cmp : α → α → Prop) [DecidableRel cmp] (dim : Fin s.length) : NDArray (Fin s[dim]) (s.eraseIdx dim) :=
  match h : dim with
  | ⟨0, h_dim⟩ =>
    have : NeZero (s.take 1).prod := ⟨ProdTake.ne.Zero.of.NeProd_0 (NeZero.ne s.prod) 1⟩
    ⟨fun q =>
      Fin.cast (ProdTake_1.eq.Get_0.of.GtLength_0 h_dim)
        (((X.data.splitAt 1).argAminmax cmp) (Fin.cast (by simp only [List.eraseIdx_zero, List.drop_one]) q))⟩
  | ⟨dim + 1, h_dim⟩ =>
    have h_lt : dim < s.tail.length := by
      simp only [List.length_tail]
      apply Lt_Sub.of.LtAdd h_dim
    have : NeZero s.tail.prod := ⟨ProdTail.ne.Zero.of.NeProd_0 (NeZero.ne s.prod)⟩
    cast
      (by
        subst h
        simp only [EraseIdx.eq.Cons_EraseIdxTail.of.GtLengthTail h_lt 1]
        congr 2
        exact List.getElem_tail h_lt)
      (NDArray.OfVector (fun i => (X.toVector i).argAminmax cmp ⟨dim, h_lt⟩))

