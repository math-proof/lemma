module
public import Def.Combinatorics.Tiling.DominoTilings.Part10
@[expose] public section


namespace DominoTilings.DominoTiling

section

variable {n m : ℕ}

instance (T : DominoTiling (n + 2) 2) : Decidable (hasVerticalFirstColumn T) := by
  unfold hasVerticalFirstColumn
  infer_instance

end

end DominoTilings.DominoTiling
