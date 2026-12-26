module
public import Mathlib
@[expose] public section


noncomputable instance EReal.inst_posPart : PosPart EReal where
  posPart := fun x ↦ if x ≥ 0 then x else 0
