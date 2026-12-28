module
public import Def.Combinatorics.Young.SchurBasics.Part4
@[expose] public section


namespace SSYT

section

variable (N : ℕ) [NeZero N]
variable {R : Type*} [CommRing R]
variable {N : ℕ} [NeZero N] {lam : NPartition N}

/-- The highest weight tableau exists for any partition. -/
instance (lam : NPartition N) : Inhabited (SSYT lam) := ⟨highestWeight lam⟩

end

end SSYT
