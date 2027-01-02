module
public import Structure.Data.Tensor.Defs
public import Def.FunctionFinProd.FunctionFinProdEraseIdx.Nat
public import Def.ListNat.SimeqSize_FinProd
public import Def.Tensor.Tensor_EraseIdx.Nat.Function_Function_Prop
public import Def.Tensor.Tensor
public import Instance.HDiv.Tensor.Type.Tensor
@[expose] public section


/--
[torch.sum](https://docs.pytorch.org/docs/stable/generated/torch.sum.html)
use (X.sum d).keepdim to keep the dimension
-/
def Tensor.sum [Add α] [Zero α] (X : Tensor α s) (d : ℕ := s.length - 1) : Tensor α (s.eraseIdx d) :=
  ⟨cast (by simp; grind) ((X.data.splitAt d).map fun x => (x.splitAt 1).sum).flatten⟩

/--
[torch.sum](https://docs.pytorch.org/docs/stable/generated/torch.sum.html)
-/
def NDArray.sum [Add α] [Zero α] (X : NDArray α s) (d : ℕ := s.length - 1) : NDArray α (s.eraseIdx d) :=
  ⟨X.data.sumAxis d⟩

/-- Sum along one axis, defaulting to the last axis. Beyond the last axis,
use a singleton sum (`x + 0`) to match the other tensor implementations. -/
def Torch.Tensor.sum {α : Type _} {s : List Nat} [Add α] [Zero α]
    (X : Torch.Tensor α s) (d : Nat := s.length - 1) : Torch.Tensor α (s.eraseIdx d) :=
  ⟨(X.data ∘ s.equivFin.symm).sumAxis d ∘ (s.eraseIdx d).equivFin⟩

/--
[torch.mean](https://docs.pytorch.org/docs/stable/generated/torch.mean.html)
Compute the mean along axis `d`, defaulting to the last axis.
use (X.mean d).keepdim to keep the dimension
-/
def Tensor.mean [Add α] [Zero α] [Div α] [NatCast α] (X : Tensor α s) (d : ℕ := s.length - 1) : Tensor α (s.eraseIdx d) :=
  let size := if h_d : d < s.length then s.get ⟨d, h_d⟩ else 1
  X.sum d / (size : α)

/-- Same mean reduction as `Tensor.mean`, for `NDArray`. -/
def NDArray.mean [Add α] [Zero α] [Div α] [NatCast α] (X : NDArray α s) (d : ℕ := s.length - 1) : NDArray α (s.eraseIdx d) :=
  let size := if h_d : d < s.length then s.get ⟨d, h_d⟩ else 1
  X.sum d / (size : α)

/-- Same mean reduction as `Tensor.mean`, for `Torch.Tensor`. -/
def Torch.Tensor.mean {α : Type _} {s : List Nat} [Add α] [Zero α] [Div α] [NatCast α]
    (X : Torch.Tensor α s) (d : Nat := s.length - 1) : Torch.Tensor α (s.eraseIdx d) :=
  X.toNDArray.mean d |>.toTorch

/--
Reduces the tensor along `d` by taking the maximum value.
[max](https://docs.pytorch.org/docs/stable/generated/torch.Tensor.max.html)
-/
def Tensor.max [NeZero s.prod] [LT α] [DecidableLT α] (X : Tensor α s) (d : ℕ := s.length - 1) : Tensor α (s.eraseIdx d) :=
  X.aminmax LT.lt d

/-- Same maximum reduction as `Tensor.max`, for `NDArray`. -/
def NDArray.max [NeZero s.prod] [LT α] [DecidableLT α] (X : NDArray α s) (d : ℕ := s.length - 1) : NDArray α (s.eraseIdx d) :=
  X.aminmax LT.lt d

/-- Reduce along axis `d` by taking the maximum, defaulting to the last axis. -/
def Torch.Tensor.max {α : Type _} {s : List Nat} [NeZero s.prod] [LT α] [DecidableLT α]
    (X : Torch.Tensor α s) (d : Nat := s.length - 1) : Torch.Tensor α (s.eraseIdx d) :=
  X.aminmax LT.lt d

/--
Reduces the tensor along `d` by taking the minimum value.
[min](https://docs.pytorch.org/docs/stable/generated/torch.Tensor.min.html)
-/
def Tensor.min [NeZero s.prod] [LT α] [DecidableLT α] (X : Tensor α s) (d : ℕ := s.length - 1) : Tensor α (s.eraseIdx d) :=
  X.aminmax GT.gt d

/-- Same minimum reduction as `Tensor.min`, for `NDArray`. -/
def NDArray.min [NeZero s.prod] [LT α] [DecidableLT α] (X : NDArray α s) (d : ℕ := s.length - 1) : NDArray α (s.eraseIdx d) :=
  X.aminmax GT.gt d

/-- Reduce along axis `d` by taking the minimum, defaulting to the last axis. -/
def Torch.Tensor.min {α : Type _} {s : List Nat} [NeZero s.prod] [LT α] [DecidableLT α]
    (X : Torch.Tensor α s) (d : Nat := s.length - 1) : Torch.Tensor α (s.eraseIdx d) :=
  X.aminmax GT.gt d

/--
[torch.prod](https://docs.pytorch.org/docs/stable/generated/torch.prod.html)
use (X.prod d).keepdim to keep the dimension
-/
def Tensor.prod [Mul α] [One α] (X : Tensor α s) (d : ℕ := s.length - 1) : Tensor α (s.eraseIdx d) :=
  ⟨cast (by simp; grind) ((X.data.splitAt d).map fun x => (x.splitAt 1).prod).flatten⟩

/--
[torch.prod](https://docs.pytorch.org/docs/stable/generated/torch.prod.html) on flat data.
The product over `d`; use `(X.prod d).keepdim` to keep the dimension.
Out-of-range dimensions preserve the data, up to the output shape cast.
-/
def NDArray.prod [Mul α] [One α] (X : NDArray α s) (d : ℕ := s.length - 1) : NDArray α (s.eraseIdx d) :=
  let rec go : (k : ℕ) → (Fin k → α) → α
    | 0, _ => 1
    | k + 1, f => f ⟨0, Nat.zero_lt_succ k⟩ * go k (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
  if h : d < s.length then
    ⟨fun i =>
      let outer := (s.take d).prod
      let axis := s[d]
      let suffix := (s.drop (d + 1)).prod
      have hp : (s.eraseIdx d).prod = outer * suffix := by
        rw [List.eraseIdx_eq_take_drop_succ, List.prod_append_nat]
      let i' := Fin.cast hp i
      if hs : suffix = 0 then
        1
      else
        let p := i'.val / suffix
        let suf := i'.val % suffix
        go axis fun a =>
          X.data ⟨p * (axis * suffix) + a.val * suffix + suf, by
            have hpos : 0 < suffix := Nat.pos_of_ne_zero hs
            have hpLt : p < outer :=
              Nat.div_lt_of_lt_mul (n := suffix) (k := outer)
                (Nat.lt_of_lt_of_eq i'.isLt (Nat.mul_comm outer suffix))
            have hsuf : suf < suffix := Nat.mod_lt _ hpos
            have ha : a.val < axis := a.isLt
            have hprod : s.prod = outer * (axis * suffix) := by
              rw [← List.take_append_drop d s, List.drop_eq_getElem_cons h, List.prod_append_nat]
              rfl
            have hlt : p * (axis * suffix) + a.val * suffix + suf < outer * (axis * suffix) :=
              calc
                p * (axis * suffix) + a.val * suffix + suf
                  < p * (axis * suffix) + a.val * suffix + suffix := Nat.add_lt_add_left hsuf _
                _ = p * (axis * suffix) + (a.val + 1) * suffix := by
                  rw [Nat.add_assoc, Nat.succ_mul]
                _ ≤ p * (axis * suffix) + axis * suffix :=
                  Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt ha)) _
                _ = (p + 1) * (axis * suffix) := (Nat.succ_mul p (axis * suffix)).symm
                _ ≤ outer * (axis * suffix) := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hpLt)
            rw [hprod]
            exact hlt⟩⟩
  else
    ⟨fun i =>
      X.data (Fin.cast (by rw [List.eraseIdx_of_length_le (Nat.le_of_not_lt h)]) i)⟩

/-- [torch.prod](https://docs.pytorch.org/docs/stable/generated/torch.prod.html) on Torch coordinates, preserving factor order. -/
def Torch.Tensor.prod {α : Type _} {s : List ℕ} [Mul α] [One α]
  (X : Torch.Tensor α s) (d : ℕ := s.length - 1) : Torch.Tensor α (s.eraseIdx d) :=
  let v := X.data ∘ s.equivFin.symm
  let p : Fin (s.eraseIdx d).prod → α :=
    cast (by simp; grind) ((v.splitAt d).map fun x => (List.ofFn (x.splitAt 1)).prod).flatten
  ⟨p ∘ (s.eraseIdx d).equivFin⟩
