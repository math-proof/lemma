module
public import Mathlib.Data.Fintype.Card
@[expose] public section


namespace MetaMathlibExt

noncomputable instance decMonotone {K y : ℕ} :
    DecidablePred (Monotone : (Fin K → Fin y) → Prop) :=
  fun g => Classical.propDecidable (Monotone g)

end MetaMathlibExt
