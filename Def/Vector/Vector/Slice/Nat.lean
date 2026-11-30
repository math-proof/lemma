module

public import Mathlib.Data.Vector.MapLemmas
public import Def.Data.List.Slice
public import Theorem.List.LengthRange.eq.Length

@[expose] public section

namespace List.Vector

def indices (s : Slice) (n : ℕ) : Vector (Fin n) (s.length n) :=
  ⟨s.range n, LengthRange.eq.Length (s := s) (n := n)⟩

end List.Vector
