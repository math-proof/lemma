module
public import Mathlib.Data.Int.Init
@[expose] public section


/-- Coerce integers to naturals, mapping negative values to zero. -/
instance instCoeIntNat : Coe ℤ ℕ := ⟨Int.toNat⟩
