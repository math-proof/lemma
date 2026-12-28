module
public import Mathlib.NumberTheory.Padics.RingHoms
public import Abbrev.PadicUnits.Type.Nat
@[expose] public section


namespace PadicUnits

noncomputable section

variable (p : ℕ) [Fact (Nat.Prime p)]

instance : CommGroup (padicUnits p) := inferInstance

end
end PadicUnits
