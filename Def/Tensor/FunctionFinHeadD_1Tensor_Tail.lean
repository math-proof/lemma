module

public import Structure.Data.Tensor.Defs
public import Def.Data.Vector.Basic.Part2
public import Lemma.List.ProdTake_1.eq.HeadD_1

@[expose] public section
open List


def Tensor.toVector (X : Tensor α s) : List.Vector (Tensor α s.tail) (s.headD 1) :=
  cast (by rw [ProdTake_1.eq.HeadD_1]) ((X.data.splitAt 1).map fun v : List.Vector α (s.drop 1).prod => (⟨cast (by simp) v⟩ : Tensor α s.tail))

/-- The leading-axis subtensors of an `NDArray`, indexed by `Fin`. -/
def NDArray.toVector (X : NDArray α s) : Fin (s.headD 1) → NDArray α s.tail :=
  match s with
  | [] => fun _ => X
  | n :: s' => fun i =>
    ⟨fun j =>
      X.data ⟨i.val * s'.prod + j.val, by
        have h : i.val < n := i.isLt
        apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt h))
        rw [Nat.succ_mul]
        exact Nat.add_lt_add_left j.isLt _⟩⟩

/-- Leading-axis slices of a Torch tensor. A scalar gives one slice, itself. -/
def Torch.Tensor.toVector {α : Type _} {s : List Nat} (X : Torch.Tensor α s) :
    Fin (s.headD 1) → Torch.Tensor α s.tail :=
  match s with
  | [] => fun _ => X
  | _ :: _ => fun i => ⟨fun j => X.data (i, j)⟩
