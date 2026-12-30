module

public import Mathlib
public import Mathlib.Algebra.Group.MinimalAxioms
public import Theorem.Analysis.Section_4_1.Part3
@[expose] public section

set_option doc.verso.suggestions false

namespace Section_4_1

/-- Lemma 4.1.3 (Addition well-defined) -/
instance Int.instAdd : Add Int where
  add := Quotient.lift₂ (fun ⟨ a, b ⟩ ⟨ c, d ⟩ ↦ (a+c) —— (b+d) ) (by
    intro ⟨ a, b ⟩ ⟨ c, d ⟩ ⟨ a', b' ⟩ ⟨ c', d' ⟩ h1 h2
    simp [eq] at *
    omega)

end Section_4_1
