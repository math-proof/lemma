module
public import Def.Data.Vector.Basic
public import Mathlib.Tactic
@[expose] public section

open Nat Lean

namespace List.Vector

def unflatten (xs : Vector α (m * n)) : Vector (Vector α n) m :=
  (range m).map fun i : Fin m =>
    -- Inline of Nat.EqMin_SubMulS: that Theorem module and
    -- Theorem.List.LengthRange.eq.Length both export a public `left`.
    cast (by
      rw [Nat.mul_comm m n, Nat.mul_comm (i : ℕ) n, ← Nat.mul_sub_left_distrib]
      rw [Nat.min_eq_left (Nat.le_mul_of_pos_right n (Nat.sub_pos_of_lt i.isLt))])
      (xs.array_slice (i * n) n)

end List.Vector

/-- The function view of `List.Vector.unflatten`: read `Fin m → Fin n → α` by pairing the
indices through `finProdFinEquiv`, mirroring `Function.flatten`. -/
def Function.unflatten {m n : ℕ} {α : Type*} (v : Fin (m * n) → α) : Fin m → Fin n → α :=
  fun i j => v (finProdFinEquiv (i, j))
