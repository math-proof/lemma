module

public import Mathlib.Data.Matrix.Basic

public meta section

/-- `α ^ [m, n]` expands to `Matrix (Fin m) (Fin n) α`. -/
syntax:80 (name := matrixPowShape) (priority := high)
  term:81 " ^ " "[" term:60 ", " term:60 "]" : term

macro_rules (kind := matrixPowShape)
  | `($α ^ [$m, $n]) => `(Matrix (Fin $m) (Fin $n) $α)


/-- Preserve the matrix type at explicitly ascribed expressions for field notation. -/
macro_rules
  | `(($f : $α ^ [$n, $m])) => `((show $α ^ [$n, $m] from $f))
