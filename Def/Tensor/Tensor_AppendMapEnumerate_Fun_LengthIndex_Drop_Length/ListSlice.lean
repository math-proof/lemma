module
public import Lemma.Bool.HEq.All_HEq
public import Lemma.List.MapEnumerateCons.eq.Cons_MapEnumerate.All_Eq
public import Lemma.List.LengthDrop_1.ge.Sub_1.GeLength.Gt_1
public import Lemma.Tensor.Length.eq.Get_0.of.GtLength
public import Def.Tensor.Tensor_ConsLength_Length_Tail.Slice
public import Def.Tensor.Tensor
@[expose] public section
open Bool Nat Int List Tensor


/-- [Torch indexing](https://docs.pytorch.org/docs/stable/tensors.html) on `Tensor`: slice successive axes. -/
def Tensor.getSlices
  (X : Tensor α s)
  (l : List Slice)
  {h_shape : l.length ≤ s.length} :
  Tensor α ((l.enumerate.map fun ⟨i, index⟩ => index.length s[i]) ++ s.drop l.length) :=
  match h_slice : l with
  | .nil =>
    X
  | index :: l =>
    match h_slices : l with
    | .nil =>
      have := Length.eq.Get_0.of.GtLength_0 (s := s) (by simpa [h_shape]) X
      have : (index.length X.length :: s.tail).prod = (index.length s[0] :: List.drop 1 s).prod := by
        aesop
      (⟨cast (by rw [this]) (X.getSlice index).data⟩ : Tensor α (index.length s[0] :: s.drop 1))
    | l'h :: l't => by
      have h_shape : s.length ≥ (index :: l).length:= by
        aesop
      have : s.length > l.length := by
        aesop
      have : (s.drop 1).length ≥ l.length:= by
        simp
        apply Le_Sub_1.of.Lt this
      let shape := l.enumerate.map fun ⟨i, index⟩ => index.length (s.drop 1)[i]
      let s_rest := (s.drop 1).drop l.length
      let indices :
        List.Vector (Fin s[0]) (index.length s[0]) :=
        List.Vector.indices index s[0]
      let tensors :
        List.Vector (List.Vector α (shape.prod * s_rest.prod)) (index.length s[0]) :=
        indices.map fun i : Fin s[0] =>
          have : i < X.length := by
            simp_all [Length.eq.Get_0.of.GtLength (by assumption) X]
          let ti : Tensor α (s.drop 1) := ⟨(X.get ⟨i.val, this⟩).data.val, by simp⟩
          have h_shape : l.length ≤ (s.drop 1).length := LengthDrop_1.ge.Sub_1.GeLength.Gt_1 (by simp_all) h_shape
          let sliced : Tensor α (shape ++ s_rest) := getSlices ti l (h_shape := h_shape)
          have h_eq : (shape ++ s_rest).prod = shape.prod * s_rest.prod := by
            simp
          cast (by rw [h_eq]) sliced.data
      have h_cons : index.length s[0] :: shape = (index :: l).enumerate.map (fun ⟨i, index⟩ => index.length s[i]) := by
        simp [shape]
        let g := fun x : Fin l.length × Slice => x.2.length s[x.1.val + 1]
        let f := fun x : Fin (l.length + 1) × Slice => x.2.length s[x.1]
        have h_all : ∀ (i: Fin l.length) (a : Slice), f ⟨
            ⟨i + 1, by
              rw [LtAddS.is.Lt]
              simp
            ⟩,
            a
          ⟩ = g ⟨i, a⟩ := by
          intro i a
          simp [f]
          simp [g]
        have := MapEnumerateCons.eq.Cons_MapEnumerate.All_Eq h_all index
        simp [f] at this
        rw [this]
      have h_prod : index.length s[0] * shape.prod = ((index :: l).enumerate.map (fun ⟨i, index⟩ => index.length s[i])).prod := by
        rw [← h_cons]
        simp
      have h_length : l.length = l't.length + 1 := by
        rw [h_slices]
        simp_all
      refine ⟨cast ?_ tensors.flatten⟩
      simp [Mul_Mul.eq.MulMul]
      rw [h_prod]
      simp [← h_length]
      congr
      .
        apply HEq.All_HEq
        .
          intros
          congr <;>
            simp_all
        .
          simp_all
      .
        simp [s_rest]
        rw [add_comm]

/-- [Torch indexing](https://docs.pytorch.org/docs/stable/tensors.html) on Torch tensors along successive axes. -/
def Torch.Tensor.getSlices (X : Torch.Tensor α s) (l : List Slice)
  {h_shape : l.length ≤ s.length} :
  Torch.Tensor α ((l.enumerate.map fun ⟨i, index⟩ => index.length s[i]) ++ s.drop l.length) :=
  match l, s with
  | [], _ => X
  | a :: l, n :: t => by
    have h : l.length ≤ t.length := Nat.le_of_succ_le_succ h_shape
    let f := fun x : Fin (l.length + 1) × Slice => x.2.length (n :: t)[x.1]
    let g := fun x : Fin l.length × Slice => x.2.length t[x.1]
    have e := MapEnumerateCons.eq.Cons_MapEnumerate.All_Eq (h₀ := l) (f := f) (g := g)
      (fun i b => by simp [f, g]) a
    change Torch.Tensor α (((a :: l).enumerate.map f) ++ t.drop l.length)
    rw [e]
    exact ⟨fun i => (Torch.Tensor.getSlices (s := t)
      ⟨fun j => X.data (a.indices n i.1, j)⟩ l (h_shape := h)).data i.2⟩

/-- [Torch indexing](https://docs.pytorch.org/docs/stable/tensors.html) for flat arrays along successive axes. -/
def NDArray.getSlices (X : NDArray α s) (l : List Slice)
  {h_shape : l.length ≤ s.length} :
  NDArray α ((l.enumerate.map fun ⟨i, index⟩ => index.length s[i]) ++ s.drop l.length) :=
  (X.toTorch.getSlices l (h_shape := h_shape)).toNDArray
