module
public import Def.Combinatorics.Enumerative.Partition.PeakGeneratingFunction.Part2
@[expose] public section


namespace MetaMathlibExt

instance {n m : ℕ} (w : Fin n → Fin m) : DecidablePred (pgf_isPeakAt w) := by
  intro i
  unfold pgf_isPeakAt
  infer_instance

end MetaMathlibExt
