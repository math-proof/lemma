module
@[expose] public section


/-- A multidimensional index with one bounded coordinate per axis. -/
@[reducible]
def List.Size : List Nat → Type
  | [] => PUnit
  | n :: s => Fin n × List.Size s
