module
public import Def.Combinatorics.Enumerative.AlternatingSums.Part2
@[expose] public section


namespace AlgebraicCombinatorics.SignedCounting

/-- Decidability for isSplitBlock -/
instance isSplitBlock_decidable (d n i : ℕ) (S : Finset ℕ) : Decidable (isSplitBlock d n i S) := by
  unfold isSplitBlock; infer_instance

end AlgebraicCombinatorics.SignedCounting
