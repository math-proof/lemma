module
public import Def.v1.Atlas.TheoryOfComputation.code.Decidability.Part9
@[expose] public section


namespace Decidability.TuringMachine.LBADecidability

section

variable {Γ : Type}
variable {Γ : Type}

/-- The set of bounded configurations of an LBA with state set `Q`, tape alphabet `Γ`, and
input bound `m` is finite when `Q` and `Γ` are. This finiteness is the basis of the decidability
of `A_LBA`: an LBA either accepts within `|Q| · m · |Γ|^m` steps or loops. -/
noncomputable instance instFintypeBoundedConfig (Q : Type) (Γ : Type) (m : ℕ)
    [Fintype Q] [DecidableEq Γ] [Fintype Γ] : Fintype (BoundedConfig Q Γ m) := by
  change Fintype (Q × Fin m × (Fin m → Γ))
  infer_instance

end

end Decidability.TuringMachine.LBADecidability
