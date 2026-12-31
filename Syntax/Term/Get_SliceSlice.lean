module
public import Mathlib.LinearAlgebra.Matrix.Defs
public meta section


namespace Matrix.BatchSlice

/-- Restrict the time axis of a batch of streams to the first `n` rows. -/
scoped syntax:max (name := batchPrefix) term noWs "[:" ", " ":" withoutPosition(term:60) "]" : term

macro_rules
  | `($x[:, :$stop]) => `((fun {h p : Nat} {α : Type _} (X : Fin h → Nat → Fin p → α) =>
      fun i : Fin h => Matrix.of fun t : Fin $stop => X i t.val) $x)

/-- Select a time interval in every stream, retaining the time axis for a single row. -/
scoped syntax:max (name := batchInterval) term noWs "[:" ", " withoutPosition(term:60) ":" withoutPosition(term:60) "]" : term

macro_rules
  | `($x[:, $start : $stop]) => do
    if let `($n + 1) := stop then
      if n.raw == start.raw then
        return ← `((fun {h p : Nat} {α : Type _} (X : Fin h → Nat → Fin p → α) =>
          fun i : Fin h => Matrix.of fun _ : Fin 1 => X i $start) $x)
    `((fun {h p : Nat} {α : Type _} (X : Fin h → Nat → Fin p → α) =>
      fun i : Fin h => Matrix.of fun t : Fin ($stop - $start) => X i ($start + t.val)) $x)

end Matrix.BatchSlice
