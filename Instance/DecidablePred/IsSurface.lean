module
public import Def.Combinatorics.IsogenyVolcano.Part2
@[expose] public section


namespace IsogenyVolcano

section

variable {ℓ : ℕ} {C : IsogenyVolcano ℓ}

instance decPredIsSurface (C : IsogenyVolcano ℓ) :
    DecidablePred C.isSurface :=
  fun v => inferInstanceAs (Decidable (C.level v = 0))

end

end IsogenyVolcano
