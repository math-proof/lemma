module
public import Def.Data.Vector.Basic.Part2
@[expose] public section


/-- Sum row-major data along axis `d`, preserving the order of addition. -/
def Function.sumAxis {s : List Nat} {α : Type*} [Add α] [Zero α]
    (v : Fin s.prod → α) (d : Nat) : Fin (s.eraseIdx d).prod → α :=
  cast (by simp; grind) ((v.splitAt d).map fun x => (List.ofFn (x.splitAt 1)).sum).flatten
