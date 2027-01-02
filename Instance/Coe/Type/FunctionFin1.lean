module
public import Mathlib.Data.Fin.VecNotation
@[expose] public section

namespace FinSingleton

-- Prefer specialized coercions such as instCoeFinFunRow.
scoped instance (priority := low) instCoeSingleton {Y : Type*} : Coe Y (Fin 1 → Y) :=
  ⟨fun a => ![a]⟩

end FinSingleton
