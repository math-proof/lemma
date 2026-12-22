import Mathlib
import Initialize.Tactic.Attr.Basic
import Def.Algebra_DescentCofaces
open CategoryTheory Opposite AlgebraicGeometry Algebra.TensorProduct Algebra.DescentCofaces
open scoped TensorProduct

/--
[AlgebraicGeometry_Scheme_existsUnique_section_of_map_i1_eq_map_i2](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_AlgebraicGeometry_Scheme_existsUnique_section_of_map_i1_eq_map_i2.lean)
-/
@[path]
private lemma main
  {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] [Module.FaithfullyFlat R A] [Algebra.FinitePresentation R A]
  {E : Sheaf Scheme.fppfTopology.{u} AddCommGrpCat.{u + 1}}
  {e : ToType (E.obj.obj (op (Spec (.of A))))}
-- given
  (he : E.obj.map (Spec.map (i₁ R A)).op e = E.obj.map (Spec.map (i₂ R A)).op e) :
-- imply
  ∃! e₀ : ToType (E.obj.obj (op (Spec (.of R)))),
      E.obj.map (Spec.map (CommRingCat.ofHom (algebraMap R A))).op e₀ = e := by
  classical
    have he' : E.obj.map (Spec.map (CommRingCat.ofHom (includeLeftRingHom : A →+* A ⊗[R] A))).op e =
        E.obj.map (Spec.map (CommRingCat.ofHom ↑(includeRight : A →ₐ[R] A ⊗[R] A))).op e := by
-- proof
      simpa only [i₁, i₂, AlgHom.toRingHom_eq_coe] using he
    have : Flat (Spec.map (CommRingCat.ofHom (algebraMap R A))) :=
      (HasRingHomProperty.Spec_iff (P := @Flat)).mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
    have : LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom (algebraMap R A))) :=
      (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mpr
        (RingHom.finitePresentation_algebraMap.mpr inferInstance)
    have : Surjective (Spec.map (CommRingCat.ofHom (algebraMap R A))) :=
      ⟨PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := R) (B := A)⟩
    have hcov : Sieve.generate (Presieve.singleton (Spec.map (CommRingCat.ofHom (algebraMap R A)))) ∈
      Scheme.fppfTopology (Spec (.of R)) :=
      Precoverage.generate_mem_toGrothendieck (Scheme.Hom.singleton_mem_fppfPrecoverage _)
    have hsh : Presheaf.IsSheaf Scheme.fppfTopology (E.obj ⋙ forget AddCommGrpCat) :=
      (Presheaf.isSheaf_iff_isSheaf_forget _ E.obj (forget _)).mp E.property
    have hsf : Presieve.IsSheafFor (E.obj ⋙ forget AddCommGrpCat)
      (Presieve.singleton (Spec.map (CommRingCat.ofHom (algebraMap R A)))) := by
      rw [Presieve.isSheafFor_iff_generate]
      exact hsh.isSheafFor _ hcov
    rw [Presieve.isSheafFor_singleton] at hsf
    refine hsf e ?_
    intro Z p₁ p₂ hp
    change E.obj.map p₁.op e = E.obj.map p₂.op e
    set q : Z ⟶ Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap R A)))
      (Spec.map (CommRingCat.ofHom (algebraMap R A))) := Limits.pullback.lift p₁ p₂ hp with hq
    have h1 : p₁ = q ≫ (pullbackSpecIso R A A).hom ≫ Spec.map (CommRingCat.ofHom includeLeftRingHom) := by
      rw [pullbackSpecIso_hom_fst, hq, Limits.pullback.lift_fst]
    have h2 : p₂ = q ≫ (pullbackSpecIso R A A).hom ≫ Spec.map (CommRingCat.ofHom ↑(includeRight : A →ₐ[R] A ⊗[R] A)) := by
      rw [pullbackSpecIso_hom_snd, hq, Limits.pullback.lift_snd]
    rw [h1, h2]
    simp only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
    rw [he']

-- created on 2026-10-23
-- updated on 2026-12-22
