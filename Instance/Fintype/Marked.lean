module
public import Abbrev.Combinatorics.Enumerative.LuckyParkingFunctions.Part2
@[expose] public section


namespace MetaMathlibExt

instance Marked.fintype' (n : ℕ) : Fintype (Marked n) := by
  unfold Marked
  infer_instance

end MetaMathlibExt
