module
public import Def.Combinatorics.Young.SchurBasics.Part6
@[expose] public section


section

variable (N : ℕ) [NeZero N]
variable {R : Type*} [CommRing R]

/-- The SSYT condition is decidable since we're quantifying over finite types. -/
instance isSSYTFillingYoung_decidable {N : ℕ} [NeZero N] (lam : NPartition N)
    (f : Filling lam) : Decidable (isSSYTFillingYoung lam f) := by
  unfold isSSYTFillingYoung
  infer_instance

end
