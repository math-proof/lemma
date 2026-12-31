import Mathlib
import Initialize.Tactic.Attr.Basic

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

/--
[AlgebraicGeometry_exists_baseChange_chart_isPullback_of_isPullback](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_AlgebraicGeometry_exists_baseChange_chart_isPullback_of_isPullback.lean)
-/
@[path]
private lemma main
  {O K Q : Type u} [CommRing O] [CommRing K] [CommRing Q] [Algebra O Q] [Algebra O K]
  {X h₀ : Scheme.{u}}
  {h₁ : X ⟶ Spec (CommRingCat.of O)}
  {h₂ : h₀ ⟶ Spec (CommRingCat.of K)}
  {h₃ : h₀ ⟶ X}
  {U : X.Opens}
  {f : (U : Scheme.{u}) ⟶ Spec (CommRingCat.of Q)}
-- given
  (h₄ : IsPullback h₃ h₂ h₁ (Spec.map (CommRingCat.ofHom (algebraMap O K))))
  (h₅ : f ≫ Spec.map (CommRingCat.ofHom (algebraMap O Q)) = U.ι ≫ h₁) :
-- imply
  ∃ fK : ((h₃ ⁻¹ᵁ U : h₀.Opens) : Scheme.{u}) ⟶ Spec (CommRingCat.of (K ⊗[O] Q)),
      fK ≫ Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R :=
-- proof
  O) (A := K) (B := Q)).toRingHom) = (h₃ ∣_ U) ≫ f ∧
       fK ≫ Spec.map (CommRingCat.ofHom (algebraMap K (K ⊗[O] Q))) = (h₃ ⁻¹ᵁ U).ι ≫ h₂ ∧
       IsPullback fK (h₃ ∣_ U) (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := O) (A := K) (B := Q)).toRingHom)) f := by
   have t : IsPullback (Spec.map (CommRingCat.ofHom (S := K ⊗[O] Q) Algebra.TensorProduct.includeLeftRingHom))
       (Spec.map (CommRingCat.ofHom (S := K ⊗[O] Q) (Algebra.TensorProduct.includeRight (R := O) (A := K) (B := Q)).toRingHom))
       (Spec.map (CommRingCat.ofHom (algebraMap O K))) (Spec.map (CommRingCat.ofHom (algebraMap O Q))) :=
     isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct O K Q)
   have s : IsPullback ((h₃ ⁻¹ᵁ U).ι ≫ h₂) (h₃ ∣_ U) (Spec.map (CommRingCat.ofHom (algebraMap O K)))
       (f ≫ Spec.map (CommRingCat.ofHom (algebraMap O Q))) := by
     rw [h₅]
     exact (isPullback_morphismRestrict h₃ U).flip.paste_horiz h₄.flip
   refine ⟨t.lift ((h₃ ⁻¹ᵁ U).ι ≫ h₂) ((h₃ ∣_ U) ≫ f) (by rw [s.w, Category.assoc]), t.lift_snd _ _ _, ?_,
     IsPullback.of_right' s t⟩
   show t.lift _ _ _ ≫ Spec.map (CommRingCat.ofHom (S := K ⊗[O] Q) Algebra.TensorProduct.includeLeftRingHom) = _
   exact t.lift_fst _ _ _


-- created on 2026-10-05
-- updated on 2026-12-31
