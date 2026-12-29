module
public import Abbrev.v1.Atlas.TheoryOfComputation.code.Decidability
@[expose] public section


namespace Decidability.TuringMachine.TuringMachine

section

variable {Γ : Type}
variable {Γ : Type}

/-- For finite alphabets, the set of finite-state TM descriptions is countable. -/
instance tmDescType_countable (Γ : Type) [Fintype Γ] [DecidableEq Γ] :
    Countable (TMDescType Γ) :=
  inferInstance

end

end Decidability.TuringMachine.TuringMachine
