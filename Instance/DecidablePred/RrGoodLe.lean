module
public import Def.Combinatorics.Enumerative.Partition.RogersRamanujan.Part3
@[expose] public section


namespace MathlibExt.Combinatorics.Enumerative.Partition.RogersRamanujanWanted

instance rrGoodLe_dec (n : ℕ) : DecidablePred (rrGoodLe n) :=
  fun m => inferInstanceAs (Decidable (rrGood m ∧ m ≤ 5 * n))

end MathlibExt.Combinatorics.Enumerative.Partition.RogersRamanujanWanted
