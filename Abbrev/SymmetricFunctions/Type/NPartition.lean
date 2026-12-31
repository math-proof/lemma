module
public import Structure.Combinatorics.Young.PieriJacobiTrudi
@[expose] public section


namespace SymmetricFunctions

/-- A filling of a non-skew shape λ. -/
abbrev Filling {N : ℕ} (lam : NPartition N) := (i : Fin N) → Fin (lam.parts i) → Fin N

end SymmetricFunctions
