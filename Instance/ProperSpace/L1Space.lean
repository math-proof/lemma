module
public import Abbrev.Probability.Process.StochasticProcessTypes
public import Mathlib.Analysis.Normed.Module.FiniteDimension
@[expose] public section


section

variable {S : Type u} [Fintype S]

instance : ProperSpace (l1Space S) := by
  infer_instance

end
