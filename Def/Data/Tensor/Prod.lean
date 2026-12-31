module

public import Def.Tensor.Tensor.Function
public import Def.Tensor.Tensor.Tensor.Function_Function
public import Def.FunctionFin_Tensor.Tensor_Cons
public import Def.ListNat.ListNat.ListNat
public import Def.Data.Vector.Basic.Part2

@[expose] public section
open Tensor


/--
[torch.prod](https://docs.pytorch.org/docs/stable/generated/torch.prod.html)
use (X.prod dim).keepdim to keep the dimension
-/
def Tensor.prod [Mul α] [One α] (X : Tensor α s) (dim : ℕ := s.length - 1) : Tensor α (s.eraseIdx dim) :=
  ⟨cast (by simp; grind) ((X.data.splitAt dim).map fun x => (x.splitAt 1).prod).flatten⟩

/--
The product over `dim`; use `(X.prod dim).keepdim` to keep the dimension.
Out-of-range dimensions preserve the data, up to the output shape cast.
-/
def NDArray.prod [Mul α] [One α] (X : NDArray α s) (dim : ℕ := s.length - 1) : NDArray α (s.eraseIdx dim) :=
  let rec go : (k : ℕ) → (Fin k → α) → α
    | 0, _ => 1
    | k + 1, f => f ⟨0, Nat.zero_lt_succ k⟩ * go k (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
  if h : dim < s.length then
    ⟨fun i =>
      let outer := (s.take dim).prod
      let axis := s[dim]
      let suffix := (s.drop (dim + 1)).prod
      have hp : (s.eraseIdx dim).prod = outer * suffix := by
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
              rw [← List.take_append_drop dim s, List.drop_eq_getElem_cons h, List.prod_append_nat]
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

