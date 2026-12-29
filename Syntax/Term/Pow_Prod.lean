module
public import Mathlib.Data.Matrix.Basic
public import Def.ListNat.Type
public import Structure.Torch.Tensor.FunctionSize
public import Structure.Tensor.FunctionFinProd
public meta section


/-- `α ^ (m × n)` expands to `Matrix (Fin m) (Fin n) α`. -/
syntax:80 (name := matrixPowProduct) (priority := high)
  term:81 " ^ " "(" term:36 " × " term:36 ")" : term

macro_rules (kind := matrixPowProduct)
  | `($α ^ ($m × $n)) => `(Matrix (Fin $m) (Fin $n) $α)

/-- `α ^ (h × d × p)` expands to `NDArray α [h, d, p]`. -/
syntax:80 (name := ndArrayPowProduct) (priority := high)
  term:81 " ^ " "(" term:36 " × " term:36 " × " term:36 ")" : term

macro_rules (kind := ndArrayPowProduct)
  | `($α ^ ($h × $d × $p)) => `(NDArray $α [$h, $d, $p])

/-- `α ^ [h × d × p]` expands to `Torch.Tensor α [h, d, p]`. -/
syntax:80 (name := torchTensorPowProduct) (priority := high)
  term:81 " ^ " "[" term:36 " × " term:36 " × " term:36 "]" : term

macro_rules (kind := torchTensorPowProduct)
  | `($α ^ [$h × $d × $p]) => `(Torch.Tensor $α [$h, $d, $p])

/-- Preserve the array type at explicitly ascribed expressions for field notation. -/
macro_rules (kind := Lean.Parser.Term.typeAscription)
  | `(($f : $α ^ ($h × $d × $p))) => `((show $α ^ ($h × $d × $p) from $f))
  | `(($f : $α ^ [$h × $d × $p])) => `((show $α ^ [$h × $d × $p] from $f))
  | `(($f : $α ^ ($m × $n))) => `((show $α ^ ($m × $n) from $f))
