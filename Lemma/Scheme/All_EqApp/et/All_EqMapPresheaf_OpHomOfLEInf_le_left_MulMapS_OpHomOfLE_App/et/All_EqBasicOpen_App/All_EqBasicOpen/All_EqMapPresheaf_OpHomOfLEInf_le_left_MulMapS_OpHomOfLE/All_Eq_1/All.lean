import Mathlib
import Initialize.Tactic.Attr.Basic
import Instance.GetElem.FunctionFin.Nat.Type.Fun_Lt
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite


/--
[AlgebraicGeometry_Scheme_Hom_app_cocycle_and_basicOpen_app_eq_inf_of_basicOpen_eq_inf](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_AlgebraicGeometry_Scheme_Hom_app_cocycle_and_basicOpen_app_eq_inf_of_basicOpen_eq_inf.lean)
-/
@[path]
private lemma main
  {X Z : Scheme.{0}}
  {f : X ⟶ Z}
  {r : ℕ}
  {V : Fin r → Z.Opens}
-- given
  (w : ∀ i _ : Fin r, Γ(Z, V[i.1]'i.isLt))
  (h₀ : ∀ i, w i i = 1)
  (h₁ : ∀ i j k : Fin r, Z.presheaf.map (homOfLE (inf_le_left : V[i.1]'i.isLt ⊓ V[j.1]'j.isLt ≤ V[i.1]'i.isLt)).op (w i k) = Z.presheaf.map (homOfLE (inf_le_left : V[i.1]'i.isLt ⊓ V[j.1]'j.isLt ≤ V[i.1]'i.isLt)).op (w i j) * Z.presheaf.map (homOfLE (inf_le_right : V[i.1]'i.isLt ⊓ V[j.1]'j.isLt ≤ V[j.1]'j.isLt)).op (w j k))
  (h₂ : ∀ i j : Fin r, Z.basicOpen (w i j) = V[i.1]'i.isLt ⊓ V[j.1]'j.isLt) :
-- imply
  (∀ i : Fin r, f.app (V[i.1]'i.isLt) (w i i) = 1) ∧
    (∀ i j k : Fin r,
      X.presheaf.map (homOfLE (inf_le_left : f ⁻¹ᵁ V[i.1]'i.isLt ⊓ f ⁻¹ᵁ V[j.1]'j.isLt ≤ f ⁻¹ᵁ V[i.1]'i.isLt)).op (f.app (V[i.1]'i.isLt) (w i k)) =
        X.presheaf.map (homOfLE (inf_le_left : f ⁻¹ᵁ V[i.1]'i.isLt ⊓ f ⁻¹ᵁ V[j.1]'j.isLt ≤ f ⁻¹ᵁ V[i.1]'i.isLt)).op (f.app (V[i.1]'i.isLt) (w i j)) * X.presheaf.map (homOfLE (inf_le_right : f ⁻¹ᵁ V[i.1]'i.isLt ⊓ f ⁻¹ᵁ V[j.1]'j.isLt ≤ f ⁻¹ᵁ V[j.1]'j.isLt)).op (f.app (V[j.1]'j.isLt) (w j k))) ∧
    (∀ i j : Fin r, X.basicOpen (f.app (V[i.1]'i.isLt) (w i j)) = f ⁻¹ᵁ V[i.1]'i.isLt ⊓ f ⁻¹ᵁ V[j.1]'j.isLt) := by
-- proof
  have nat : ∀ {U U' : Z.Opens} {W : X.Opens} (h : U ≤ U') (h' : W ≤ f ⁻¹ᵁ U') (h'' : W ≤ f ⁻¹ᵁ U)
    (x : Γ(Z, U')),
    X.presheaf.map (homOfLE h').op (f.app U' x) =
      X.presheaf.map (homOfLE h'').op (f.app U (Z.presheaf.map (homOfLE h).op x)) := by
    intro U U' W h h' h'' x
    have e := congrArg (fun φ => (X.presheaf.map (homOfLE h'').op).hom (φ.hom x)) (f.naturality (homOfLE h).op)
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at e
    have hh : (homOfLE h').op = ((Opens.map f.base).map (homOfLE h).op.unop).op ≫ (homOfLE h'').op :=
      Quiver.Hom.unop_inj (Subsingleton.elim _ _)
    rw [e]
    change _ = (X.presheaf.map ((Opens.map f.base).map (homOfLE h).op.unop).op ≫
      X.presheaf.map (homOfLE h'').op).hom (f.app U' x)
    rw [← Functor.map_comp, ← hh]
  have hpre : ∀ i j : Fin r, f ⁻¹ᵁ V[i.1]'i.isLt ⊓ f ⁻¹ᵁ V[j.1]'j.isLt ≤ f ⁻¹ᵁ (V[i.1]'i.isLt ⊓ V[j.1]'j.isLt) := fun i j x hx => hx
  refine ⟨fun i => by rw [h₀, map_one], fun i j k => ?_, fun i j => ?_⟩
  · rw [nat (inf_le_left : V[i.1]'i.isLt ⊓ V[j.1]'j.isLt ≤ V[i.1]'i.isLt) inf_le_left (hpre i j) (w i k),
      nat (inf_le_left : V[i.1]'i.isLt ⊓ V[j.1]'j.isLt ≤ V[i.1]'i.isLt) inf_le_left (hpre i j) (w i j),
      nat (inf_le_right : V[i.1]'i.isLt ⊓ V[j.1]'j.isLt ≤ V[j.1]'j.isLt) inf_le_right (hpre i j) (w j k), h₁, map_mul, map_mul]
  ·
    rw [← Scheme.preimage_basicOpen, h₂]
    rfl


-- created on 2026-10-05
-- updated on 2026-12-17
