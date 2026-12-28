module
public import Def.v1.Atlas.ArithmeticGeometry.code.RiemannRoch.Part2
@[expose] public section


namespace FunctionFieldAdeleRing

section

variable {F : Type*} [Field F] {P : Type*} {O : P → ValuationSubring F}
variable (k : Type*) [Field k] [Algebra k F]
variable [ConstantField k (O := O)]

/-- The $k$-algebra structure on the adele ring induced by the diagonal embedding. -/
noncomputable instance instAlgebra : Algebra k (FunctionFieldAdeleRing F P O) :=
  (diagonalRingHom k).toAlgebra

end

end FunctionFieldAdeleRing
