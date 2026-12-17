module

public import Def.Data.Vector.Basic
public import Mathlib.Data.Nat.Basic

@[expose] public section

open Nat Lean

namespace List.Vector

def transpose (xs : Vector (Vector α n) m) : Vector (Vector α m) n :=
  (range n).map fun j => (range m).map fun i => xs[i][j]

end List.Vector

/-- The function view of `List.Vector.transpose`: swap the two `Fin` indices, so
`(transpose v) j i = v i j`. -/
def Function.transpose {m n : ℕ} {α : Type*} (v : Fin m → Fin n → α) : Fin n → Fin m → α :=
  fun j i => v i j
