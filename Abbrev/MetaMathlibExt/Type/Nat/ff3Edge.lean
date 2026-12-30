module
public import Mathlib.Data.Fintype.Card
@[expose] public section


namespace MetaMathlibExt

abbrev ff3Edge (n : ℕ) :=
  (Fin 3 × Fin n) ⊕ (Fin 2 × Fin (n + 1))

end MetaMathlibExt
