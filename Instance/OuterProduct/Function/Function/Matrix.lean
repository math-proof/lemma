module
public import Class.OuterProduct.Type.Type.OutParamType
public import Mathlib.Data.Matrix.Mul
@[expose] public section


/-- Outer product of two functions: `(outerProduct a b) i j = a i * b j`,
i.e. `outerProduct a b = Matrix.vecMulVec a b`. -/
instance instOuterProductFunctionFunctionMatrix {m n : Type*} {α : Type*} [Mul α] :
  OuterProduct (m → α) (n → α) (Matrix m n α) where
  outerProduct := Matrix.vecMulVec
