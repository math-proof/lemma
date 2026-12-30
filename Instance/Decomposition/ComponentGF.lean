module
public import Structure.RingTheory.GradedAlgebra.MultigradedPolynomialModule
@[expose] public section


namespace MetaMathlibExt

section

variable {K : Type u} [Field K] {n : ℕ}
variable {F W : Type u} [AddCommGroup F] [Module (MvPolynomial (Fin n) K) F]
  [Module K F] [AddCommGroup W] [Module (MvPolynomial (Fin n) K) W] [Module K W]
variable (gF : MultigradedPolynomialModule K n F)
  (gW : MultigradedPolynomialModule K n W)

@[instance_reducible]
instance mgsyz_sourceDecomposition : DirectSum.Decomposition gF.component :=
  gF.decomposition

end

end MetaMathlibExt
