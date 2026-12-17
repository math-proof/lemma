module
public import Class.Transpose
public import Def.FunctionFin_Function.FunctionFin_Function
@[expose] public section


/-- Transpose a `Fin`-indexed matrix-shaped function by swapping its two indices. -/
instance (priority := high - 1) instTransposeFunctionFinFunctionFin {m n : ℕ} {α : Type*} :
    Transpose (Fin m → Fin n → α) (Fin n → Fin m → α) where
  transpose := Function.transpose
