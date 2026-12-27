module
public import Mathlib
@[expose] public section


namespace ModularForm

open scoped CongruenceSubgroup MatrixGroups ModularForm in
/-- Cusp forms of weight `k` for an arbitrary subgroup `Γ ≤ SL(2, ℤ)`. -/
abbrev CuspFormForSubgroup (Γ : Subgroup SL(2, ℤ)) (k : ℤ) :=
  CuspForm Γ k

end ModularForm
