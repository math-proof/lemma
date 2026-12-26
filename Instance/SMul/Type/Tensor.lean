module
public import Structure.Data.Tensor.Defs
@[expose] public section


/-- Scalar multiplication on `Tensor α s` via elementwise multiplication. -/
instance [Mul α] : SMul α (Tensor α s) where
  smul r X := ⟨X.data.map (r * ·)⟩
