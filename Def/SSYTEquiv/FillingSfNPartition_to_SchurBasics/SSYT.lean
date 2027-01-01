module
public import Theorem.Combinatorics.Young.SSYTEquiv
@[expose] public section



/-- Convert a SymmetricFunctions.SSYT to a Filling for SchurBasics.schurPoly. -/
def SSYTEquiv.sfSSYT_to_Filling {N : ℕ} [NeZero N] {μ : SymmetricFunctions.NPartition N}
    (T : SymmetricFunctions.SSYT μ) : Filling (sfNPartition_to_SchurBasics μ) :=
  fun c => T.entries c.val.1 ⟨c.val.2, by
    have hc := c.prop
    rw [NPartition.mem_youngDiagram, sfNPartition_to_SchurBasics_parts] at hc
    exact hc⟩

