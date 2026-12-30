module
public import Instance.Analysis.Section_4_1.Part4
@[expose] public section

namespace Section_4_1

instance Int.instNeg : Neg Int where
  neg := Quotient.lift (fun ⟨a, b⟩ ↦ b —— a) (by
    intro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [PreInt.eq, eq] at *
    omega)

end Section_4_1
