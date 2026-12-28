module
public import Def.HopfAlgebra.Function.Type
@[expose] public section


/-- The right-dual `H`-action on the linear dual `V^*` coming from a Hopf algebra `H`:
`(a · f)(v) = f(S(a) · v)`. -/
noncomputable def Module.Dual.rightDualAction {k : Type*} [CommSemiring k] {H : Type*}
    [Semiring H] [Algebra k H] [HopfAlgebra k H] {V : Type*} [AddCommGroup V] [Module k V]
    [Module H V] [SMulCommClass k H V] (a : H) (f : Module.Dual k V) : Module.Dual k V :=
  f.comp (HopfAlgebra.rightDualSMulMap (k := k) (HopfAlgebra.antipode k a))
