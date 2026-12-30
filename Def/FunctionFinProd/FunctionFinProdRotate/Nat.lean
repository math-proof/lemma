module
public import Def.Data.Vector.Basic.Part2
@[expose] public section


/-- Rotate the axes of row-major data left by `i` positions. -/
def Function.rotate {s : List Nat} {α : Type*} (v : Fin s.prod → α) (i : Nat) :
    Fin (s.rotate i).prod → α :=
  cast (by simp [List.rotate]) (v.splitAt (i % s.length)).transpose.flatten
