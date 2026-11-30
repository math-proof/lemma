module

public import Def.Vector.Vector.Slice.Nat

@[expose] public section

namespace Slice

/-- The function view of `List.Vector.indices`: the entry at `i` is the `i`-th index of the
slice. -/
def indices (s : Slice) (n : ℕ) : Fin (s.length n) → Fin n :=
  fun i => (List.Vector.indices s n).get i

end Slice
