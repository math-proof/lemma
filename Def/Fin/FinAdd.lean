module
public import Mathlib.Data.Nat.Init
@[expose] public section


namespace Fin

/-- Even coordinate `2t` of an interleaved pair in `Fin (d + d)`. -/
def stepEven {d : ℕ} (t : Fin d) : Fin (d + d) :=
  ⟨2 * (t : ℕ), by
    have ht := t.isLt
    omega⟩

/-- Odd coordinate `2t + 1` of an interleaved pair in `Fin (d + d)`. -/
def stepOdd {d : ℕ} (t : Fin d) : Fin (d + d) :=
  ⟨2 * (t : ℕ) + 1, by
    have ht := t.isLt
    omega⟩

end Fin
