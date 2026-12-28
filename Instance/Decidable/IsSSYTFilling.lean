module
public import Def.Combinatorics.Young.SchurBasics.Part10
@[expose] public section


section

variable (N : ℕ) [NeZero N]
variable {R : Type*} [CommRing R]

/-- The SSYT condition is decidable since we're quantifying over finite types. -/
instance isSSYTFilling_decidable {N : ℕ} [NeZero N] (lam mu : NPartition N)
    (f : SkewFilling lam mu) : Decidable (isSSYTFilling lam mu f) := by
  unfold isSSYTFilling
  infer_instance

end
