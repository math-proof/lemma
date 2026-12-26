module
public import Def.Combinatorics.ConsecutiveCyclicPrimeLabeling.Part2
@[expose] public section


namespace MetaMathlibExt

instance decidableIsConsecutiveCyclicPrimeLabeling (n offset : ℕ) :
    Decidable (IsConsecutiveCyclicPrimeLabeling n offset) := by
  unfold IsConsecutiveCyclicPrimeLabeling LadderAdj Nat.Coprime
  infer_instance

end MetaMathlibExt
