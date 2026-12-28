module
public import Def.Combinatorics.Young.SchurBasics.Part9
@[expose] public section


section

variable (N : ℕ) [NeZero N]
variable {R : Type*} [CommRing R]

/-- Fillings are finite. -/
noncomputable instance skewFilling_fintype {N : ℕ} [NeZero N] (lam mu : NPartition N) :
    Fintype (SkewFilling lam mu) :=
  @Fintype.ofFinite _ Pi.finite

end
