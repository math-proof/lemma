module
public import Def.RingTheory.GradedAlgebra.MultigradedHilbertSyzygy.Part13
@[expose] public section


namespace MetaMathlibExt

abbrev mgsyz_ιk (K : Type u) [Field K] (n : ℕ)
    (M : Type u) [AddCommGroup M] [Module (MvPolynomial (Fin n) K) M]
    [Module K M] (targetGraded : MultigradedPolynomialModule K n M)
    [Module.Finite (MvPolynomial (Fin n) K) M] (k : ℕ) : Type u :=
  mgsyz_ι (K := K) n (mgsyz_stage K n M targetGraded k)

abbrev mgsyz_Fk (K : Type u) [Field K] (n : ℕ)
    (M : Type u) [AddCommGroup M] [Module (MvPolynomial (Fin n) K) M]
    [Module K M] (targetGraded : MultigradedPolynomialModule K n M)
    [Module.Finite (MvPolynomial (Fin n) K) M] (k : ℕ) : Type u :=
  mgsyz_ιk K n M targetGraded k →₀ MvPolynomial (Fin n) K

end MetaMathlibExt
