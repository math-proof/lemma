module
public import Mathlib.Data.Int.Order.Basic
public import Def.Order.Miscellaneous
@[expose] public section


namespace Int

/-- Index in `Fin (2 * k + 1)` obtained by clipping `z` to `[-k, k]` and shifting by `k`. -/
def clipped_index (k : ℕ) (z : ℤ) : Fin (2 * k + 1) :=
  have h1 : (-k : ℤ) ≤ clip z (-k) k := le_min (le_max_right _ _) (by omega)
  have h2 : clip z (-k) k ≤ (k : ℤ) := min_le_right _ _
  have h0 : 0 ≤ (k : ℤ) + clip z (-k) k := by omega
  have hcast : (((k : ℤ) + clip z (-k) k).toNat : ℤ) = (k : ℤ) + clip z (-k) k :=
    Int.toNat_of_nonneg h0
  ⟨((k : ℤ) + clip z (-k) k).toNat, by omega⟩

end Int
