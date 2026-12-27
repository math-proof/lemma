import Mathlib
import Initialize.Tactic.Attr.Basic
open CategoryTheory


noncomputable def post
  {k G : Type u}
  [CommRing k]
  [Group G]
  (U : Subgroup G)
  {X X' : Rep.{u} k G} (f : X ⟶ X') :
  Rep.coind U.subtype (Rep.res U.subtype X) ⟶ Rep.coind U.subtype (Rep.res U.subtype X') :=
  Rep.ofHom (LinearMap.intertwiningMap_of_isIntertwiningMap
    (Representation.coind U.subtype (Rep.res U.subtype X).ρ) (Representation.coind U.subtype (Rep.res U.subtype X').ρ)
    { toFun := fun y => ⟨fun g => f.hom ((y : G → X) g), fun u g => by
      show f.hom ((y : G → X) (U.subtype u * g)) = X'.ρ (U.subtype u) (f.hom ((y : G → X) g))
      rw [y.2 u g]
      exact Rep.hom_comm_apply f _ _⟩
      map_add' := fun y y' => Subtype.ext (funext fun g => by
        show f.hom ((y : G → X) g + (y' : G → X) g) = f.hom ((y : G → X) g) + f.hom ((y' : G → X) g)
        rw [map_add])
      map_smul' := fun c y => Subtype.ext (funext fun g => by
        show f.hom (c • (y : G → X) g) = c • f.hom ((y : G → X) g)
        rw [map_smul]) }
    (fun h y => rfl))

/--
[Rep_exists_coind_map_ker_trace](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_Rep_exists_coind_map_ker_trace.lean)
-/
@[path]
private lemma main
  {k G : Type u} [CommRing k] [Group G]
  {U : Subgroup G} [U.FiniteIndex]
  {φ : G}
  {X X' K K' : Rep.{u} k G}
  {f : X ⟶ X'}
  {ι : X ⟶ Rep.coind U.subtype (Rep.res U.subtype X)}
  {τ : Rep.coind U.subtype (Rep.res U.subtype X) ⟶ X}
  {ι' : X' ⟶ Rep.coind U.subtype (Rep.res U.subtype X')}
  {τ' : Rep.coind U.subtype (Rep.res U.subtype X') ⟶ X'}
  {i : K ⟶ Rep.coind U.subtype (Rep.res U.subtype X)}
  {E : Rep.coind U.subtype (Rep.res U.subtype X) ⟶ K}
  {i' : K' ⟶ Rep.coind U.subtype (Rep.res U.subtype X')}
  {E' : Rep.coind U.subtype (Rep.res U.subtype X') ⟶ K'}
-- given
  (h₀ : ∀ (x : X) (g : G), ((ι.hom x : Rep.coind U.subtype (Rep.res U.subtype X)) : G → X) g = X.ρ g x)
  (h₁ : ∀ y : Rep.coind U.subtype (Rep.res U.subtype X), τ.hom y = ∑ᶠ c : G ⧸ U, X.ρ c.out ((y : G → X) (c.out)⁻¹))
  (h₂ : ∀ (x : X') (g : G), ((ι'.hom x : Rep.coind U.subtype (Rep.res U.subtype X')) : G → X') g = X'.ρ g x)
  (h₃ : ∀ y : Rep.coind U.subtype (Rep.res U.subtype X'), τ'.hom y = ∑ᶠ c : G ⧸ U, X'.ρ c.out ((y : G → X') (c.out)⁻¹))
  (h₄ : Function.Injective i'.hom)
  (h₅ : ∀ y : Rep.coind U.subtype (Rep.res U.subtype X'), τ'.hom y = 0 ↔ ∃ κ : K', i'.hom κ = y)
  (h₆ : ∀ (y : Rep.coind U.subtype (Rep.res U.subtype X)) (g : G), ((i.hom (E.hom y) : Rep.coind U.subtype (Rep.res U.subtype X)) : G → X) g = X.ρ φ ((y : G → X) (φ⁻¹ * g)) - (y : G → X) g)
  (h₇ : ∀ (y : Rep.coind U.subtype (Rep.res U.subtype X')) (g : G), ((i'.hom (E'.hom y) : Rep.coind U.subtype (Rep.res U.subtype X')) : G → X') g = X'.ρ φ ((y : G → X') (φ⁻¹ * g)) - (y : G → X') g)
  (h₈ : ∀ y : Rep.coind U.subtype (Rep.res U.subtype X), τ.hom y = 0 ↔ ∃ κ : K, i.hom κ = y) :
-- imply
  ∃ (Yf : Rep.coind U.subtype (Rep.res U.subtype X) ⟶ Rep.coind U.subtype (Rep.res U.subtype X')) (Kf : K ⟶ K'),
      (∀ (y : Rep.coind U.subtype (Rep.res U.subtype X)) (g : G), ((Yf.hom y : Rep.coind U.subtype (Rep.res U.subtype X')) : G → X') g = f.hom ((y : G → X) g)) ∧
      Kf ≫ i' = i ≫ Yf ∧ ι ≫ Yf = f ≫ ι' ∧ E ≫ Kf = Yf ≫ E' ∧ τ ≫ f = Yf ≫ τ' := by
-- proof
  classical
    let Yf := post U f
    have hYf : ∀ (y : Rep.coind U.subtype (Rep.res U.subtype X)) (g : G),
        ((Yf.hom y : Rep.coind U.subtype (Rep.res U.subtype X')) : G → X') g = f.hom ((y : G → X) g) :=
      fun _ _ => rfl
    have hτnat : ∀ y, τ'.hom (Yf.hom y) = f.hom (τ.hom y) := by
      intro y
      classical
      have : Fintype (G ⧸ U) := Fintype.ofFinite _
      rw [h₃, h₁, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hYf, Rep.hom_comm_apply]
    have hland : ∀ κ : K, Yf.hom (i.hom κ) ∈ LinearMap.range i'.hom.toLinearMap := by
      intro κ
      obtain ⟨κ', hκ'⟩ := (h₅ _).1 (by rw [hτnat, (h₈ _).2 ⟨κ, rfl⟩, map_zero])
      exact ⟨κ', hκ'⟩
    let eI := LinearEquiv.ofInjective i'.hom.toLinearMap h₄
    let KfL : K →ₗ[k] K' :=
      eI.symm.toLinearMap ∘ₗ LinearMap.codRestrict (LinearMap.range i'.hom.toLinearMap) (Yf.hom.toLinearMap ∘ₗ i.hom.toLinearMap) hland
    have hKfL : ∀ κ : K, i'.hom (KfL κ) = Yf.hom (i.hom κ) := by
      intro κ
      have := eI.apply_symm_apply ⟨Yf.hom (i.hom κ), hland κ⟩
      exact congrArg Subtype.val this
    have hcomm : ∀ g κ, i'.hom (KfL (K.ρ g κ)) = i'.hom (K'.ρ g (KfL κ)) := fun g κ => by
      show i'.hom (KfL (K.ρ g κ)) = i'.hom (K'.ρ g (KfL κ))
      rw [hKfL, Rep.hom_comm_apply i g κ, Rep.hom_comm_apply Yf g, Rep.hom_comm_apply i' g, hKfL]
    let Kf : K ⟶ K' := Rep.ofHom (KfL.intertwiningMap_of_isIntertwiningMap K.ρ K'.ρ (fun g κ => h₄ (hcomm g κ)))
    have hKf : ∀ κ : K, i'.hom (Kf.hom κ) = Yf.hom (i.hom κ) := hKfL
    refine ⟨Yf, Kf, hYf, ?_, ?_, ?_, ?_⟩
    ·
      apply Rep.hom_ext
      exact DFunLike.ext _ _ fun κ => hKf κ
    ·
      apply Rep.hom_ext
      refine DFunLike.ext _ _ fun x => Subtype.ext (funext fun g => ?_)
      show ((Yf.hom (ι.hom x) : Rep.coind U.subtype (Rep.res U.subtype X')) : G → X') g = ((ι'.hom (f.hom x) : Rep.coind U.subtype (Rep.res U.subtype X')) : G → X') g
      rw [hYf, h₀, h₂, Rep.hom_comm_apply]
    ·
      apply Rep.hom_ext
      refine DFunLike.ext _ _ fun y => ?_
      show Kf.hom (E.hom y) = E'.hom (Yf.hom y)
      apply h₄
      rw [hKf]
      apply Subtype.ext; funext g
      rw [hYf, h₆, h₇, map_sub, Rep.hom_comm_apply, hYf, hYf]
    ·
      apply Rep.hom_ext
      exact DFunLike.ext _ _ fun y => (hτnat y).symm


-- created on 2026-10-23
-- updated on 2026-12-24
