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


public section

/--
Reduces the tensor along `dim` by taking the minimum/maximum value.
[aminmax](https://pytorch.org/docs/stable/generated/torch.Tensor.aminmax.html)
-/
def Tensor.aminmax [NeZero s.prod] (X : Tensor α s) (cmp : α → α → Prop) [DecidableRel cmp] (dim : ℕ := s.length - 1) : Tensor α (s.eraseIdx dim) :=
  if h_dim : dim < s.length then
    match h : dim with
    | 0 =>
      have : NeZero (s.take 1).prod := ⟨ProdTake.ne.Zero.of.NeProd_0 (NeZero.ne s.prod) 1⟩
      ⟨cast (by simp) ((X.data.splitAt 1).aminmax cmp)⟩
    | dim + 1 =>
      have h_lt : dim < s.tail.length := by
        simp
        apply Lt_Sub.of.LtAdd h_dim
      have : NeZero s.tail.prod := ⟨ProdTail.ne.Zero.of.NeProd_0 (NeZero.ne s.prod)⟩
      cast
        (by simp_all [EraseIdx.eq.Cons_EraseIdxTail.of.GtLengthTail h_lt 1])
        (Tensor.OfVector (X.toVector.map (·.aminmax cmp dim)))
  else
    cast (by simp at h_dim; rw [EqEraseIdx.of.LeLength h_dim]) X

private def ndArrayAminmaxValue (cmp : α → α → Prop) [DecidableRel cmp] :
    (n : ℕ) → (n ≠ 0) → (Fin n → α) → α
  | 0, h_n, _ => False.elim (h_n rfl)
  | n + 1, _, f =>
    if h_n : n = 0 then
      f 0
    else
      let tail := ndArrayAminmaxValue cmp n h_n (fun i => f i.succ)
      if cmp (f 0) tail then tail else f 0

/-- Same reduction as `Tensor.aminmax`, indexed directly by the flat `NDArray` data. -/
def NDArray.aminmax [NeZero s.prod] (X : NDArray α s) (cmp : α → α → Prop) [DecidableRel cmp] (dim : ℕ := s.length - 1) : NDArray α (s.eraseIdx dim) :=
  if h_dim : dim < s.length then
    ⟨fun q =>
      let outer := (s.take dim).prod
      let axis := s[dim]
      let suffix := (s.drop (dim + 1)).prod
      have h_drop : s.drop dim = s[dim] :: s.drop (dim + 1) :=
        List.drop_eq_getElem_cons h_dim
      have h_prod : s.prod = outer * (axis * suffix) := by
        rw [← List.prod_take_mul_prod_drop s dim, h_drop, List.prod_cons]
      have h_out : (s.eraseIdx dim).prod = outer * suffix := by
        rw [List.eraseIdx_eq_take_drop_succ, List.prod_append_nat]
      have h_axis : axis ≠ 0 := by
        intro h_zero
        apply NeZero.ne s.prod
        rw [h_prod, h_zero]
        simp
      let p := (finProdFinEquiv (m := outer) (n := suffix)).symm (Fin.cast h_out q)
      let x : Fin axis → α := fun a =>
        X.data (Fin.cast h_prod.symm
          (finProdFinEquiv (p.1, finProdFinEquiv (a, p.2))))
      ndArrayAminmaxValue cmp axis h_axis x⟩
  else
    cast (by simp at h_dim; rw [EqEraseIdx.of.LeLength h_dim]) X

/--
Reduces the tensor along `dim` by returning the indices of the minimum/maximum values.
Analogous to `Tensor.aminmax` but returns indices.
-/
def Tensor.argAminmax [NeZero s.prod] (X : Tensor α s) (cmp : α → α → Prop) [DecidableRel cmp] (dim : Fin s.length) : Tensor (Fin s[dim]) (s.eraseIdx dim) :=
  match h : dim with
  | ⟨0, h_dim⟩ =>
    have : NeZero (s.take 1).prod := ⟨ProdTake.ne.Zero.of.NeProd_0 (NeZero.ne s.prod) 1⟩
    ⟨cast (by simp_all [ProdTake_1.eq.Get_0.of.GtLength_0 h_dim]) ((X.data.splitAt 1).argAminmax cmp)⟩
  | ⟨dim + 1, h_dim⟩ =>
    have h_lt : dim < s.tail.length := by
      simp
      apply Lt_Sub.of.LtAdd h_dim
    have : NeZero s.tail.prod := ⟨ProdTail.ne.Zero.of.NeProd_0 (NeZero.ne s.prod)⟩
    cast
      (by simp_all [EraseIdx.eq.Cons_EraseIdxTail.of.GtLengthTail h_lt 1])
      (Tensor.OfVector (X.toVector.map (·.argAminmax cmp ⟨dim, h_lt⟩)))

