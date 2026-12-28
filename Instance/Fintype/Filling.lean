module
public import Def.Combinatorics.Young.SchurBasics.Part5
@[expose] public section


section

variable (N : ℕ) [NeZero N]
variable {R : Type*} [CommRing R]

/-- Fillings are finite. -/
noncomputable instance filling_fintype {N : ℕ} [NeZero N] (lam : NPartition N) :
    Fintype (Filling lam) :=
  @Fintype.ofFinite _ Pi.finite

end
