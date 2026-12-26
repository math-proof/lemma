module
public import Def.Combinatorics.Tiling.DominoTilings.Part6
@[expose] public section


namespace DominoTilings.DominoTiling

section

variable {n m : ℕ}

instance (T : DominoTiling n m) (k : ℕ) : Decidable (T.hasFaultAt k) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

end

end DominoTilings.DominoTiling
