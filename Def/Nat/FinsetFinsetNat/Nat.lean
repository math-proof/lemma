module
public import Def.Combinatorics.Enumerative.AlternatingSums
@[expose] public section
open AlgebraicCombinatorics.SignedCounting


/-- The "moving" sets: acceptable sets whose partners are also acceptable. -/
def Nat.movingSets (n m : ℕ) : Finset (Finset ℕ) :=
  (acceptableSets n m).filter (fun I => partner I ∈ acceptableSets n m)

/-- The "fixed" sets: acceptable sets whose partners are not acceptable. -/
def Nat.fixedSets (n m : ℕ) : Finset (Finset ℕ) :=
  (acceptableSets n m).filter (fun I => partner I ∉ acceptableSets n m)
