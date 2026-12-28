module
public import Def.v1.Atlas.TheoryOfComputation.code.Decidability.Part8
@[expose] public section


namespace Decidability.TuringMachine.LBADecidability

section

variable {Γ : Type}
variable {Γ : Type}

/-- Acceptance of an LBA description is decidable (classically). Constructively this follows
from the finiteness of LBA configurations, which bounds the search for an accepting run. -/
noncomputable instance lbaDesc_accepts_decidable
    (d : LBADesc Γ) : Decidable d.accepts := Classical.dec _

end

end Decidability.TuringMachine.LBADecidability
