module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Tactic.TypeStar

/-!
# Pointwise scalar arithmetic on indexed functions

`a + c` / `a * c` for `a : Fin n → α` and `c : α` act entrywise, the function view of
`Instance.Data.Vector.Basic.Arithmetic`'s `HAdd (Vector α n) α` / `HMul (Vector α n) α`.
`a / c` is that same entrywise action for any finitely indexed `a : ι → α`.
-/

@[expose] public section

/-- `a + c` adds the scalar `c` to every entry of `a : Fin n → α`. -/
instance instHAddFinFun {n : ℕ} {α : Type u} [Add α] : HAdd (Fin n → α) α (Fin n → α) where
  hAdd a c := fun i => a i + c

/-- `a - c` subtracts the scalar `c` from every entry of `a : Fin n → α`. -/
instance instHSubFinFun {n : ℕ} {α : Type u} [Sub α] : HSub (Fin n → α) α (Fin n → α) where
  hSub a c := fun i => a i - c

/-- `a / c` divides every entry of a finitely indexed `a : ι → α` by the scalar `c`. -/
instance instHDivFintypeFun {ι : Type*} {α : Type u} [Fintype ι] [Div α] :
    HDiv (ι → α) α (ι → α) where
  hDiv a c := fun i => a i / c

/-- `a * c` multiplies every entry of `a : Fin n → α` by the scalar `c`. -/
instance instHMulFinFun {n : ℕ} {α : Type u} [Mul α] : HMul (Fin n → α) α (Fin n → α) where
  hMul a c := fun i => a i * c

/-- `c * a` multiplies every entry of `a : Fin n → α` by the scalar `c`. -/
instance instHMulFinFunLeft {n : ℕ} {α : Type u} [Mul α] : HMul α (Fin n → α) (Fin n → α) where
  hMul c a := fun i => c * a i

/-- `a ^ b` raises every entry of `a : Fin n → α` to the matching entry of `b : Fin n → β`. -/
instance instHPowFinFun {n : ℕ} {α : Type u} {β : Type v} [HPow α β α] :
    HPow (Fin n → α) (Fin n → β) (Fin n → α) where
  hPow a b := fun i => a i ^ b i

/-- `a ≤ b` compares every entry of `a b : Fin n → α` pointwise. -/
instance instLEFinFun {n : ℕ} {α : Type u} [LE α] : LE (Fin n → α) where
  le a b := ∀ i, a i ≤ b i

/-- `a < b` compares every entry of `a b : Fin n → α` pointwise. -/
instance instLTFinFun {n : ℕ} {α : Type u} [LT α] : LT (Fin n → α) where
  lt a b := ∀ i, a i < b i
