module
public import Def.Nat.FinsetNat.FinsetNat.Nat
@[expose] public section


/-- The smallest split block index (as a natural number) -/
noncomputable def Nat.smallestSplitBlockIdx (d n : ℕ) (S : Finset ℕ)
    (hne : (splitBlockIndices d n S).Nonempty) : ℕ :=
  (splitBlockIndices d n S).min' hne
