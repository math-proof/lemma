module
public import Structure.RingTheory.GradedAlgebra.MultigradedPolynomialModule
@[expose] public section


namespace MetaMathlibExt

universe u

open MvPolynomial

noncomputable section

section mgsyz_KernelGrading

variable {K : Type u} [Field K] {n : ℕ}
variable {F W : Type u} [AddCommGroup F] [Module (MvPolynomial (Fin n) K) F]
  [Module K F] [AddCommGroup W] [Module (MvPolynomial (Fin n) K) W] [Module K W]
variable (gF : MultigradedPolynomialModule K n F)
  (gW : MultigradedPolynomialModule K n W)

@[instance_reducible]
instance mgsyz_targetDecomposition : DirectSum.Decomposition gW.component :=
  gW.decomposition

end mgsyz_KernelGrading

section mgsyz_HomogeneousSpan

variable (K : Type u) [Field K] (n : ℕ) {W : Type u}
  [AddCommGroup W] [Module (MvPolynomial (Fin n) K) W] [Module K W]
variable (gW : MultigradedPolynomialModule K n W)

@[instance_reducible]
instance mgsyz_homogeneousSpanDecomposition :
    DirectSum.Decomposition gW.component := gW.decomposition

end mgsyz_HomogeneousSpan
end
end MetaMathlibExt
