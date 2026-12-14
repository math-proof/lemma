module

public import Class.Transpose

public section


namespace Transpose

/-- Transpose a receiver using its typeclass instance. -/
scoped postfix:1024 "ᵀ" => Transpose.transpose

end Transpose
