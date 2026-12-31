module
public import Mathlib
public import Theorem.Int.LocalRing.ResidueField.DVRBijective
public section


namespace HenselianLocalRing

/--
[HenselianLocalRing_of_isAdicComplete_maximalIdeal](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_HenselianLocalRing_of_isAdicComplete_maximalIdeal.lean)
-/
theorem of_isAdicComplete_maximalIdeal
  [CommRing R] [IsLocalRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R] :
-- imply
  HenselianLocalRing R := by
-- proof
  refine { is_henselian := fun f hf a₀ h₁ h₂ => ?_ }
  exact HenselianRing.is_henselian f hf a₀ h₁
    (h₂.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R)))

end HenselianLocalRing

namespace DVRResidue

/--
[residueFieldMapAlgHom_bijective_of_isAdicComplete](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/LocalRing/ResidueField/DVRComplete.lean)
-/
theorem residueFieldMapAlgHom_bijective_of_isAdicComplete
  [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [CommRing C] [IsDomain C] [IsDiscreteValuationRing C] [Algebra A B] [Algebra A C] [Module.Finite A B] [Module.Finite A C] [IsLocalHom (algebraMap A B)] [IsLocalHom (algebraMap A C)] [Algebra.Etale A B] [IsAdicComplete (IsLocalRing.maximalIdeal C) C] :
-- imply
  Function.Bijective
    (residueFieldMapAlgHom (A := A) (B := B) (C := C)) := by
-- proof
  let : HenselianLocalRing C :=
    HenselianLocalRing.of_isAdicComplete_maximalIdeal (R := C)
  exact residueFieldMapAlgHom_bijective

end DVRResidue

namespace DVRResidue

/--
[exists_algEquiv_lift_residueField_of_isAdicComplete](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/LocalRing/ResidueField/DVRComplete.lean)
-/
theorem exists_algEquiv_lift_residueField_of_isAdicComplete
  [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [CommRing C] [IsDomain C] [IsDiscreteValuationRing C] [Algebra A B] [Algebra A C] [Module.Finite A B] [Module.Finite A C] [IsLocalHom (algebraMap A B)] [IsLocalHom (algebraMap A C)] [Algebra.Etale A B] [Algebra.Etale A C] [IsAdicComplete (IsLocalRing.maximalIdeal B) B] [IsAdicComplete (IsLocalRing.maximalIdeal C) C]
-- given
  (e : IsLocalRing.ResidueField B ≃ₐ[IsLocalRing.ResidueField A] IsLocalRing.ResidueField C) :
-- imply
  ∃ e' : B ≃ₐ[A] C,
    residueFieldMapAlgHom e'.toAlgHom = e.toAlgHom ∧
    residueFieldMapAlgHom e'.symm.toAlgHom = e.symm.toAlgHom := by
-- proof
  let : HenselianLocalRing B :=
    HenselianLocalRing.of_isAdicComplete_maximalIdeal (R := B)
  let : HenselianLocalRing C :=
    HenselianLocalRing.of_isAdicComplete_maximalIdeal (R := C)
  exact exists_algEquiv_lift_residueField e

end DVRResidue


-- created on 2026-10-20
-- updated on 2026-12-31
