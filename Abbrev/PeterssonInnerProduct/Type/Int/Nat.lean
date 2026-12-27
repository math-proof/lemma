module
public import Mathlib
@[expose] public section


namespace PeterssonInnerProduct

open scoped CongruenceSubgroup MatrixGroups ModularForm in
/-- Cusp forms of weight `k` for the congruence subgroup `Γ₀(N) ≤ SL(2, ℤ)`. -/
abbrev CuspFormGamma0 (N : ℕ) (k : ℤ) :=
  CuspForm (CongruenceSubgroup.Gamma0 N : Subgroup SL(2, ℤ)) k

end PeterssonInnerProduct
