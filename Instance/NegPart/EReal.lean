module
public import Mathlib
@[expose] public section


noncomputable instance EReal.inst_negPart : NegPart EReal where
  negPart := fun x ↦ if x ≤ 0 then -x else 0
