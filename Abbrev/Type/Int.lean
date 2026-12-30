module
public import Mathlib
@[expose] public section
open scoped CongruenceSubgroup MatrixGroups ModularForm Topology Manifold


/-- Cusp forms of weight `k` for the full modular group `SL(2, ℤ) = Γ(1)` (modular
forms vanishing at every cusp). -/
abbrev CuspFormForSL2Z (k : ℤ) := CuspForm (Γ(1) : Subgroup SL(2, ℤ)) k
