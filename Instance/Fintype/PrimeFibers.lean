module
public import Abbrev.NumberTheory.NumberField.Ideal.Counting
public import Instance.Fintype.Brace
public import Instance.Fintype.Subtype.PrimesOverSpanBrace1
@[expose] public section


namespace NumberField.Ideal

section

variable (K : Type*) [Field K] [NumberField K]

noncomputable instance instFintypePrimeFibers (M : ℕ) :
    Fintype (primeFibers K M) := by
  infer_instance

end

end NumberField.Ideal
