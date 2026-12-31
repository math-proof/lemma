module
public import Def.Tensor.Tensor_Permute.Int.FinLength
@[expose] public section
open Bool Nat Int List Lean Tensor


/--
[torch.transpose](https://docs.pytorch.org/docs/stable/generated/torch.transpose.html)
-/
def Tensor.transpose (X : Tensor α s) (i j : ℕ) : Tensor α (s.swap i j) :=
  if h_eq : i = j then
    cast (by simp_all [List.swap_self]) X
  else if h : i ≥ s.length ∨ j ≥ s.length then
    cast (by obtain hi | hj := h <;> simp_all) X
  else
    have h : i ⊔ j < s.length := by
      simp_all
    let args : ℕ × ℕ := if i > j then ⟨j, i⟩ else ⟨i, j⟩
    have h_ite : (args : ℕ × ℕ) = if i > j then ⟨j, i⟩ else ⟨i, j⟩ := rfl
    let ⟨i, j⟩ := args
    have h_lt := Lt.of.Prod.eq.IteGt.Ne h_eq h_ite
    have h : i ⊔ j < s.length := by
      simp_all [Max.of.Prod.eq.IteGt h_ite]
    have h_i : i < s.length := by
      simp_all
    have h_j : j < s.length := by
      simp_all
    let d := j - i
    have h_j' : j < (s.permute ⟨i, h_i⟩ (d - 1)).length := by
      simpa
    cast
      (by
        apply Eq.Eq.UFn (f := Tensor α)
        rw [Eq.symm (Swap.eq.PermutePermute.of.Lt.GtLength h_j h_lt)]
        rw [Swap.of.Prod.eq.IteGt h_ite]
      )
      ((X.permute ⟨i, h_i⟩ (d - 1)).permute ⟨j, h_j'⟩ (-d))

/-- The `NDArray` counterpart of `Tensor.transpose`, acting directly on flat function data. -/
def NDArray.transpose (X : NDArray α s) (i j : ℕ) : NDArray α (s.swap i j) :=
  if h_eq : i = j then
    cast (by simp_all [List.swap_self]) X
  else if h : i ≥ s.length ∨ j ≥ s.length then
    cast (by obtain hi | hj := h <;> simp_all) X
  else
    have h : i ⊔ j < s.length := by
      simp_all
    let args : ℕ × ℕ := if i > j then ⟨j, i⟩ else ⟨i, j⟩
    have h_ite : (args : ℕ × ℕ) = if i > j then ⟨j, i⟩ else ⟨i, j⟩ := rfl
    let ⟨i, j⟩ := args
    have h_lt := Lt.of.Prod.eq.IteGt.Ne h_eq h_ite
    have h : i ⊔ j < s.length := by
      simp_all [Max.of.Prod.eq.IteGt h_ite]
    have h_i : i < s.length := by
      simp_all
    have h_j : j < s.length := by
      simp_all
    let d := j - i
    have h_j' : j < (s.permute ⟨i, h_i⟩ (d - 1)).length := by
      simpa
    cast
      (by
        apply Eq.Eq.UFn (f := NDArray α)
        rw [Eq.symm (Swap.eq.PermutePermute.of.Lt.GtLength h_j h_lt)]
        rw [Swap.of.Prod.eq.IteGt h_ite]
      )
      ((X.permute ⟨i, h_i⟩ (d - 1)).permute ⟨j, h_j'⟩ (-d))

/-- Swap two axes by permuting them in opposite directions. -/
def Torch.Tensor.transpose {α : Type _} {s : List Nat} (X : Torch.Tensor α s) (i j : Nat) : Torch.Tensor α (s.swap i j) :=
  if h_eq : i = j then
    cast (by simp_all [List.swap_self]) X
  else if h : i ≥ s.length ∨ j ≥ s.length then
    cast (by obtain hi | hj := h <;> simp_all) X
  else
    have h : i ⊔ j < s.length := by
      simp_all
    let args : Nat × Nat := if i > j then ⟨j, i⟩ else ⟨i, j⟩
    have h_ite : (args : Nat × Nat) = if i > j then ⟨j, i⟩ else ⟨i, j⟩ := rfl
    let ⟨i, j⟩ := args
    have h_lt := Nat.Lt.of.Prod.eq.IteGt.Ne h_eq h_ite
    have h : i ⊔ j < s.length := by
      simp_all [Nat.Max.of.Prod.eq.IteGt h_ite]
    have h_i : i < s.length := by
      simp_all
    have h_j : j < s.length := by
      simp_all
    let d := j - i
    have h_j' : j < (s.permute ⟨i, h_i⟩ (d - 1)).length := by
      simpa
    cast
      (by
        apply congrArg (Torch.Tensor α)
        rw [Eq.symm (Swap.eq.PermutePermute.of.Lt.GtLength h_j h_lt)]
        rw [Swap.of.Prod.eq.IteGt h_ite]
      )
      ((X.permute ⟨i, h_i⟩ (d - 1)).permute ⟨j, h_j'⟩ (-d))
