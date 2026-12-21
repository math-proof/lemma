module
public import Notation.Algebra.Power
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.EllipticCurves.code.Isogenies.Part13
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open Polynomial ProjectiveCurve WeierstrassCurve WeierstrassCurve.Affine Isogeny IsogenyStandardForm IsogenyStandardForm.Isogeny IsogenyStandardForm.WithCurveData
open scoped Polynomial.Bivariate
open MvPolynomial


/--
[dehomogenize_X_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Isogenies.lean)
-/
@[path]
private lemma main
  {k : Type u} [CommRing k] :
-- imply
  dehomogenize (MvPolynomial.X (R := k) (0 : Fin 3)) = Polynomial.C Polynomial.X := by
-- proof
  simp [dehomogenize, dehomogenizeHom, MvPolynomial.eval₂Hom_X']

/--
[dehomogenize_X_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Isogenies.lean)
-/
@[path]
private lemma dehomogenize_X_one_path
  {k : Type u} [CommRing k] :
-- imply
  dehomogenize (MvPolynomial.X (R := k) (1 : Fin 3)) = (Polynomial.X : k[X][Y]) := by
-- proof
  simp [dehomogenize, dehomogenizeHom, MvPolynomial.eval₂Hom_X']

/--
[dehomogenize_X_two](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Isogenies.lean)
-/
@[path]
private lemma dehomogenize_X_two_path
  {k : Type u} [CommRing k] :
-- imply
  dehomogenize (MvPolynomial.X (R := k) (2 : Fin 3)) = (1 : k[X][Y]) := by
-- proof
  simp [dehomogenize, dehomogenizeHom, MvPolynomial.eval₂Hom_X']

/--
[dehomogenize_C](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Isogenies.lean)
-/
@[path]
private lemma dehomogenize_C_path
  {k : Type u} [CommRing k]
  {a : k} :
-- imply
  dehomogenize (MvPolynomial.C a : MvPolynomial (Fin 3) k) = Polynomial.C (Polynomial.C a) := by
-- proof
  simp [dehomogenize, dehomogenizeHom]

/--
[AffinePointOver.evalRingHom_mk](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Isogenies.lean)
-/
@[path]
private lemma affinePointOver_evalRingHom_mk_path
  {k : Type u} [CommRing k]
  {L : Type v} [CommRing L] [Algebra k L]
  {f₀ p : k[X][Y]}
  {P : AffinePointOver f₀ L} :
-- imply
  P.evalRingHom (AdjoinRoot.mk f₀ p) = Polynomial.eval₂ (Polynomial.eval₂RingHom (algebraMap k L) P.x) P.y p :=
-- proof
  AdjoinRoot.lift_mk P.on_curve p

/--
[AffinePoint.evalRingHom_mk](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Isogenies.lean)
-/
@[path]
private lemma affinePoint_evalRingHom_mk_path
  {k : Type u} [CommRing k]
  {f₀ p : k[X][Y]}
  {P : AffinePoint f₀} :
-- imply
  P.evalRingHom (AdjoinRoot.mk f₀ p) = Polynomial.eval₂ (Polynomial.evalRingHom P.x) P.y p :=
-- proof
  AdjoinRoot.lift_mk P.on_curve p

/--
[Morphism.isMorphism](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Isogenies.lean)
-/
@[path]
private lemma morphism_isMorphism_path
  {k : Type u} [CommRing k]
  {f₁ f₂ : k[X][Y]} [IsDomain (CoordinateRing f₁)]
  {φ : Morphism f₁ f₂} :
-- imply
  φ.toRationalMap.IsMorphism :=
-- proof
  φ.regular_everywhere

/--
[mem_projectiveCurvePoints_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Isogenies.lean)
-/
@[path]
private lemma mem_projectiveCurvePoints_iff_path
  [Field L]
  {k : Type u} [CommRing k] [Algebra k L]
  {f : MvPolynomial (Fin 3) k}
  {P : ProjectivePlane L} :
-- imply
  P ∈ ProjectiveCurvePoints f L ↔ MvPolynomial.aeval P.rep f = 0 :=
-- proof
  Iff.rfl

/--
[coordinateRing_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Isogenies.lean)
-/
@[path]
private lemma coordinateRing_eq_path
  {F : Type u} [Field F]
  {W : WeierstrassCurve.Affine F} :
-- imply
  W.CoordinateRing = ProjectiveCurve.CoordinateRing W.polynomial :=
-- proof
  rfl

/--
[map_add](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Isogenies.lean)
-/
@[path]
private lemma map_add_path
  {F : Type u} [Field F] [DecidableEq F]
  {E₁ E₂ : WeierstrassCurve.Affine F}
  {φ : Isogeny E₁ E₂}
  {P Q : E₁.Point} :
-- imply
  φ (P + Q) = φ P + φ Q :=
-- proof
  φ.toAddMonoidHom.map_add P Q

/--
[map_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Isogenies.lean)
-/
@[path]
private lemma map_zero_path
  {F : Type u} [Field F] [DecidableEq F]
  {E₁ E₂ : WeierstrassCurve.Affine F}
  {φ : Isogeny E₁ E₂} :
-- imply
  φ (0 : E₁.Point) = 0 :=
-- proof
  φ.toAddMonoidHom.map_zero

/--
[map_neg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Isogenies.lean)
-/
@[path]
private lemma map_neg_path
  {F : Type u} [Field F] [DecidableEq F]
  {E₁ E₂ : WeierstrassCurve.Affine F}
  {φ : Isogeny E₁ E₂}
  {P : E₁.Point} :
-- imply
  φ (-P) = -φ P :=
-- proof
  φ.toAddMonoidHom.map_neg P

/--
[comp_apply](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Isogenies.lean)
-/
@[path]
private lemma comp_apply_path
  {F : Type u} [Field F] [DecidableEq F]
  {E₁ E₂ E₃ : WeierstrassCurve.Affine F}
  {ψ : Isogeny E₂ E₃}
  {φ : Isogeny E₁ E₂}
  {P : E₁.Point} :
-- imply
  (comp ψ φ) P = ψ (φ P) :=
-- proof
  rfl

/--
[id_apply](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Isogenies.lean)
-/
@[path]
private lemma id_apply_path
  {F : Type u} [Field F] [DecidableEq F]
  {E : WeierstrassCurve.Affine F}
  {P : E.Point} :
-- imply
  (Isogeny.id E) P = P :=
-- proof
  rfl

/--
[v_cube_dvd_t_sq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Isogenies.lean)
-/
@[path]
private lemma v_cube_dvd_t_sq_path
  {F : Type u} [Field F]
  {α : WithCurveData F} :
-- imply
  α.v³ ∣ α.t² := by
-- proof
  apply α.coprime_vw.pow_left.dvd_of_dvd_mul_right
  exact ⟨α.s² * α.f₁, α.identity.symm⟩

/--
[t_sq_dvd_v_cube_f₁](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Isogenies.lean)

`t² ∣ v³·f₁`.
-/
@[path]
private lemma t_sq_dvd_v_cube_f1_path
  {F : Type u} [Field F]
-- given
  (α : WithCurveData F) :
-- imply
  α.t² ∣ α.v³ * α.f₁ := by
-- proof
  apply α.coprime_st.symm.pow.dvd_of_dvd_mul_right
  rw [show α.v³ * α.f₁ * α.s² = α.v³ * (α.s² * α.f₁) by ring]
  exact ⟨α.w, α.identity⟩

/--
[isRoot_t_of_isRoot_v](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Isogenies.lean)
-/
@[path]
private lemma isRoot_t_of_isRoot_v_path
  {F : Type u} [Field F]
  {α : WithCurveData F}
  {x₀ : F}
-- given
  (h_v : Polynomial.IsRoot α.v x₀) :
-- imply
  Polynomial.IsRoot α.t x₀ := by
-- proof
  rw [← Polynomial.dvd_iff_isRoot] at h_v ⊢
  exact (Polynomial.prime_X_sub_C x₀).dvd_of_dvd_pow
    (dvd_trans (dvd_pow_self _ (by norm_num : 3 ≠ 0))
      (dvd_trans (pow_dvd_pow_of_dvd h_v 3) (v_cube_dvd_t_sq_path (α := α))))

/--
[isRoot_v_of_isRoot_t](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Isogenies.lean)
-/
@[path]
private lemma isRoot_v_of_isRoot_t_path
  {F : Type u} [Field F]
  {α : WithCurveData F}
  {x₀ : F}
-- given
  (h_t : Polynomial.IsRoot α.t x₀) :
-- imply
  Polynomial.IsRoot α.v x₀ := by
-- proof
  rw [← Polynomial.dvd_iff_isRoot] at h_t ⊢
  set p := Polynomial.X - Polynomial.C x₀ with hp_def
  have h_prime : Prime p := Polynomial.prime_X_sub_C x₀
  have hpne : p ≠ 0 := Polynomial.X_sub_C_ne_zero x₀
  have h1 : p² ∣ α.v³ * α.f₁ :=
    dvd_trans (pow_dvd_pow_of_dvd h_t 2) (t_sq_dvd_v_cube_f1_path (α := α))
  have h2 : p ∣ α.v³ * α.f₁ :=
    dvd_trans (dvd_pow_self _ (by norm_num : 2 ≠ 0)) h1
  obtain h3 | h3 := h_prime.dvd_or_dvd h2
  ·
    exact h_prime.dvd_of_dvd_pow h3
  ·
    obtain ⟨g, hg⟩ := h3
    have h1' : p² ∣ α.v³ * (p * g) := hg ▸ h1
    have h1'' : p² ∣ p * (α.v³ * g) := by rwa [show α.v³ * (p * g) = p * (α.v³ * g) by ring] at h1'
    have h4 : p ∣ α.v³ * g := by
      rw [pow_succ, pow_one] at h1''
      exact (mul_dvd_mul_iff_left hpne).mp h1''
    obtain h5 | h5 := h_prime.dvd_or_dvd h4
    · exact h_prime.dvd_of_dvd_pow h5
    ·
      exfalso
      exact Polynomial.not_isUnit_X_sub_C x₀
        (α.squarefree_f₁ _ (hg ▸ mul_dvd_mul_left _ h5))

/--
[isRoot_v_iff_isRoot_t](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Isogenies.lean)
-/
@[path]
private lemma isRoot_v_iff_isRoot_t_path
  {F : Type u} [Field F]
  {α : WithCurveData F}
  {x₀ : F} :
-- imply
  Polynomial.IsRoot α.v x₀ ↔ Polynomial.IsRoot α.t x₀ :=
-- proof
  ⟨isRoot_t_of_isRoot_v_path (α := α), isRoot_v_of_isRoot_t_path (α := α)⟩

/--
[not_in_kernel_of_v_ne_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Isogenies.lean)
-/
@[path]
private lemma not_in_kernel_of_v_ne_zero_path
  {F : Type u} [Field F] [DecidableEq F]
  {E₁ E₂ : WeierstrassCurve.Affine F}
  {α : Isogeny E₁ E₂}
  {p_rep : IsogenyRepresentation E₁ E₂ α}
  {x₀ y₀ : F}
-- given
  (h_pt : E₁.Nonsingular x₀ y₀)
  (h_v : eval x₀ p_rep.v ≠ 0) :
-- imply
  α (WeierstrassCurve.Affine.Point.some x₀ y₀ h_pt) ≠ 0 := by
-- proof
  obtain ⟨h₂, hrep⟩ := p_rep.represents x₀ y₀ h_pt h_v
  show α.toAddMonoidHom (WeierstrassCurve.Affine.Point.some x₀ y₀ h_pt) ≠ 0
  rw [hrep]
  exact WeierstrassCurve.Affine.Point.some_ne_zero h₂

/--
[in_kernel_of_v_eq_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Isogenies.lean)
-/
@[path]
private lemma in_kernel_of_v_eq_zero_path
  {F : Type u} [Field F] [DecidableEq F]
  {E₁ E₂ : WeierstrassCurve.Affine F}
  {α : Isogeny E₁ E₂}
  {p_rep : IsogenyRepresentation E₁ E₂ α}
  {x₀ y₀ : F}
-- given
  (h_pt : E₁.Nonsingular x₀ y₀)
  (h_v : eval x₀ p_rep.v = 0) :
-- imply
  α (WeierstrassCurve.Affine.Point.some x₀ y₀ h_pt) = 0 := by
-- proof
  apply p_rep.maps_poles_to_zero x₀ y₀ h_pt h_v
  intro hu_eq
  exact (Polynomial.irreducible_X_sub_C x₀).not_isUnit
    (p_rep.coprime_uv.isUnit_of_dvd'
      (Polynomial.dvd_iff_isRoot.mpr hu_eq)
      (Polynomial.dvd_iff_isRoot.mpr h_v))

/--
[kernel_iff_v_eq_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Isogenies.lean)
-/
@[path]
private lemma kernel_iff_v_eq_zero_path
  {F : Type u} [Field F] [DecidableEq F]
  {E₁ E₂ : WeierstrassCurve.Affine F}
  {α : Isogeny E₁ E₂}
  {p_rep : IsogenyRepresentation E₁ E₂ α}
  {x₀ y₀ : F}
-- given
  (h_pt : E₁.Nonsingular x₀ y₀) :
-- imply
  α (WeierstrassCurve.Affine.Point.some x₀ y₀ h_pt) = 0 ↔ eval x₀ p_rep.v = 0 := by
-- proof
  constructor
  ·
    intro hker
    by_contra h_v
    exact not_in_kernel_of_v_ne_zero_path h_pt h_v hker
  ·
    intro h_v
    exact in_kernel_of_v_eq_zero_path h_pt h_v

/--
[finite_nonsingular_fibers](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Isogenies.lean)
-/
@[path]
private lemma finite_nonsingular_fibers_path
  {F : Type u} [Field F] [DecidableEq F]
  {E₁ : WeierstrassCurve.Affine F}
  {x₀ : F} :
-- imply
  Set.Finite {y : F | E₁.Nonsingular x₀ y} := by
-- proof
  apply (Polynomial.finite_setOfPred_isRoot (show Polynomial.map (evalRingHom x₀) E₁.polynomial ≠ 0 from (WeierstrassCurve.Affine.monic_polynomial.map (evalRingHom x₀)).ne_zero)).subset
  intro y hy
  simp only [Set.mem_ofPred_eq, Polynomial.IsRoot] at hy ⊢
  have hroot : E₁.polynomial.evalEval x₀ y = 0 :=
    (E₁.nonsingular_iff x₀ y).mp hy |>.1
  rw [Polynomial.map_evalRingHom_eval, hroot]

/--
[pointToCoords_injective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Isogenies.lean)
-/
@[path]
private lemma pointToCoords_injective_path
  {F : Type u} [Field F] [DecidableEq F]
  {E₁ : WeierstrassCurve.Affine F} :
-- imply
  Function.Injective (pointToCoords (E₁ := E₁)) := by
-- proof
  intro P Q h
  obtain _ | ⟨x, y, hxy⟩ := P
  ·
    obtain _ | ⟨x', y', hxy'⟩ := Q
    · rfl
    · simp [pointToCoords] at h
  ·
    obtain _ | ⟨x', y', hxy'⟩ := Q
    ·
      simp [pointToCoords] at h
    ·
      simp [pointToCoords] at h
      obtain ⟨hx, hy⟩ := h
      subst hx; subst hy; rfl

/--
[isogeny_kernel_finite_of_rep](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Isogenies.lean)
-/
@[path]
private lemma isogeny_kernel_finite_of_rep_path
  {F : Type u} [Field F] [DecidableEq F]
  {E₁ E₂ : WeierstrassCurve.Affine F}
  {α : Isogeny E₁ E₂}
  {p_rep : IsogenyRepresentation E₁ E₂ α} :
-- imply
  Set.Finite {P : E₁.Point | α P = 0} := by
-- proof
  apply Set.Finite.of_finite_image (f := pointToCoords)
  ·
    apply Set.Finite.subset (s := {none} ∪
      Option.some '' (⋃ x₀ ∈ {x | p_rep.v.IsRoot x}, {x₀} ×ˢ {y | E₁.Nonsingular x₀ y}))
    ·
      apply Set.Finite.union
      · exact Set.finite_singleton none
      ·
        apply Set.Finite.image
        exact (Polynomial.finite_setOfPred_isRoot p_rep.v_ne_zero).biUnion
          (fun x₀ _ => Set.Finite.prod (Set.finite_singleton x₀)
            (finite_nonsingular_fibers_path (E₁ := E₁) (x₀ := x₀)))
    ·
      intro z hz
      obtain ⟨P, hP, rfl⟩ := hz
      simp only [Set.mem_ofPred_eq] at hP
      cases P with
      | zero => exact Set.mem_union_left _ (Set.mem_singleton _)
      | some x₀ y₀ h_pt =>
        apply Set.mem_union_right
        refine ⟨(x₀, y₀), ?_, rfl⟩
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_singleton_iff]
        exact ⟨x₀, (kernel_iff_v_eq_zero_path (E₁ := E₁) (E₂ := E₂) (α := α) (p_rep := p_rep) (x₀ := x₀) (y₀ := y₀) h_pt).mp hP, rfl, h_pt⟩
  ·
    exact (pointToCoords_injective_path (E₁ := E₁)).injOn
/- Corollary: the kernel of any isogeny between short Weierstrass curves is a
finite set of points. Combined with `isogeny_standard_form`, this is a key
finiteness statement underlying the degree theory of isogenies. -/

/--
[eval](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Isogenies.lean)
-/
@[path]
private lemma eval_eq_path
  {k : Type u} [CommRing k]
  {a : k} :
-- imply
  Polynomial.eval₂RingHom (algebraMap k k) a = Polynomial.evalRingHom a :=
-- proof
  ProjectiveCurve.eval₂RingHom_algebraMap_self a

/--
[t_sq_dvd_v_cube_f](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Isogenies.lean)
-/
@[path]
private lemma t_sq_dvd_v_cube_f_eq_path
  {F : Type u} [Field F]
  {α : WithCurveData F} :
-- imply
  α.t² ∣ α.v³ * α.f₁ :=
-- proof
  t_sq_dvd_v_cube_f1_path (α := α)

/--
[RationalMapTriple.isEquiv_refl](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Isogenies.lean)
-/
@[path]
private lemma isEquiv_refl_eq_path
  {k : Type u} [CommRing k]
  {f₁ f₂ : MvPolynomial (Fin 3) k}
  {t : RationalMapTriple f₁ f₂} :
-- imply
  t.IsEquiv t :=
-- proof
  IsogenyStandardForm.WithCurveData.RationalMapTriple.isEquiv_refl t

/--
[RationalMapTriple.isEquiv_symm](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Isogenies.lean)
-/
@[path]
private lemma isEquiv_symm_eq_path
  {k : Type u} [CommRing k]
  {f₁ f₂ : MvPolynomial (Fin 3) k}
  {t₁ t₂ : RationalMapTriple f₁ f₂}
-- given
  (h : t₁.IsEquiv t₂) :
-- imply
  t₂.IsEquiv t₁ :=
-- proof
  IsogenyStandardForm.WithCurveData.RationalMapTriple.isEquiv_symm h

/--
[RationalMapTriple.isEquiv_trans_of_prime](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Isogenies.lean)
-/
@[path]
private lemma isEquiv_trans_of_prime_eq_path
  {k : Type u} [CommRing k]
  {f₁ f₂ : MvPolynomial (Fin 3) k}
  {t₁ t₂ t₃ : RationalMapTriple f₁ f₂}
-- given
  (h_prime : (Ideal.span ({f₁} : Set (MvPolynomial (Fin 3) k))).IsPrime)
  (h_12 : t₁.IsEquiv t₂)
  (h_23 : t₂.IsEquiv t₃) :
-- imply
  t₁.IsEquiv t₃ :=
-- proof
  IsogenyStandardForm.WithCurveData.RationalMapTriple.isEquiv_trans_of_prime h_prime h_12 h_23

/--
[dehomogenize_X_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Isogenies.lean)
-/
public abbrev ProjectiveCurve.dehomogenize_X_zero
  {k : Type u} [CommRing k] :
  dehomogenize (MvPolynomial.X (R := k) (0 : Fin 3)) = Polynomial.C Polynomial.X :=
  main (k := k)

/--
[dehomogenize_X_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Isogenies.lean)
-/
public abbrev ProjectiveCurve.dehomogenize_X_one
  {k : Type u} [CommRing k] :
  dehomogenize (MvPolynomial.X (R := k) (1 : Fin 3)) = (Polynomial.X : k[X][Y]) :=
  dehomogenize_X_one_path (k := k)

/--
[dehomogenize_X_two](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Isogenies.lean)
-/
public abbrev ProjectiveCurve.dehomogenize_X_two
  {k : Type u} [CommRing k] :
  dehomogenize (MvPolynomial.X (R := k) (2 : Fin 3)) = (1 : k[X][Y]) :=
  dehomogenize_X_two_path (k := k)

/--
[dehomogenize_C](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Isogenies.lean)
-/
public abbrev ProjectiveCurve.dehomogenize_C
  {k : Type u} [CommRing k]
  {a : k} :
  dehomogenize (MvPolynomial.C a : MvPolynomial (Fin 3) k) = Polynomial.C (Polynomial.C a) :=
  dehomogenize_C_path (k := k) (a := a)

/--
[AffinePointOver.evalRingHom_mk](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Isogenies.lean)
-/
public abbrev ProjectiveCurve.AffinePointOver.evalRingHom_mk
  {k : Type u} [CommRing k]
  {L : Type v} [CommRing L] [Algebra k L]
  {f₀ p : k[X][Y]}
  {P : AffinePointOver f₀ L} :
  P.evalRingHom (AdjoinRoot.mk f₀ p) = Polynomial.eval₂ (Polynomial.eval₂RingHom (algebraMap k L) P.x) P.y p :=
  affinePointOver_evalRingHom_mk_path (k := k) (f₀ := f₀) (L := L) (P := P) (p := p)

/--
[AffinePoint.evalRingHom_mk](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Isogenies.lean)
-/
public abbrev ProjectiveCurve.AffinePoint.evalRingHom_mk
  {k : Type u} [CommRing k]
  {f₀ p : k[X][Y]}
  {P : AffinePoint f₀} :
  P.evalRingHom (AdjoinRoot.mk f₀ p) = Polynomial.eval₂ (Polynomial.evalRingHom P.x) P.y p :=
  affinePoint_evalRingHom_mk_path (k := k) (f₀ := f₀) (P := P) (p := p)

/--
[Morphism.isMorphism](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Isogenies.lean)
-/
public abbrev ProjectiveCurve.Morphism.isMorphism
  {k : Type u} [CommRing k]
  {f₁ f₂ : k[X][Y]} [IsDomain (CoordinateRing f₁)]
  {φ : Morphism f₁ f₂} :
  φ.toRationalMap.IsMorphism :=
  morphism_isMorphism_path (k := k) (f₁ := f₁) (f₂ := f₂) (φ := φ)

/--
[mem_projectiveCurvePoints_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Isogenies.lean)
-/
public abbrev ProjectiveCurve.mem_projectiveCurvePoints_iff
  [Field L]
  {k : Type u} [CommRing k] [Algebra k L]
  {f : MvPolynomial (Fin 3) k}
  {P : ProjectivePlane L} :
  P ∈ ProjectiveCurvePoints f L ↔ MvPolynomial.aeval P.rep f = 0 :=
  mem_projectiveCurvePoints_iff_path (k := k) (f := f) (P := P)

/--
[coordinateRing_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Isogenies.lean)
-/
public abbrev WeierstrassCurve.Affine.coordinateRing_eq
  {F : Type u} [Field F]
  {W : WeierstrassCurve.Affine F} :
  W.CoordinateRing = ProjectiveCurve.CoordinateRing W.polynomial :=
  coordinateRing_eq_path (F := F) (W := W)

/--
[map_add](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Isogenies.lean)
-/
public abbrev Isogeny.map_add
  {F : Type u} [Field F] [DecidableEq F]
  {E₁ E₂ : WeierstrassCurve.Affine F}
  {_ : WeierstrassCurve.Affine F}
  {φ : Isogeny E₁ E₂}
  {P Q : E₁.Point} :
  φ (P + Q) = φ P + φ Q :=
  map_add_path (F := F) (E₁ := E₁) (E₂ := E₂) (φ := φ) (P := P) (Q := Q)

/--
[map_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Isogenies.lean)
-/
public abbrev Isogeny.map_zero
  {F : Type u} [Field F] [DecidableEq F]
  {E₁ E₂ : WeierstrassCurve.Affine F}
  {_ : WeierstrassCurve.Affine F}
  {φ : Isogeny E₁ E₂} :
  φ (0 : E₁.Point) = 0 :=
  map_zero_path (F := F) (E₁ := E₁) (E₂ := E₂) (φ := φ)

/--
[map_neg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Isogenies.lean)
-/
public abbrev Isogeny.map_neg
  {F : Type u} [Field F] [DecidableEq F]
  {E₁ E₂ : WeierstrassCurve.Affine F}
  {_ : WeierstrassCurve.Affine F}
  {φ : Isogeny E₁ E₂}
  {P : E₁.Point} :
  φ (-P) = -φ P :=
  map_neg_path (F := F) (E₁ := E₁) (E₂ := E₂) (φ := φ) (P := P)

/--
[comp_apply](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Isogenies.lean)
-/
public abbrev Isogeny.comp_apply
  {F : Type u} [Field F] [DecidableEq F]
  {E₁ E₂ E₃ : WeierstrassCurve.Affine F}
  {ψ : Isogeny E₂ E₃}
  {φ : Isogeny E₁ E₂}
  {P : E₁.Point} :
  (comp ψ φ) P = ψ (φ P) :=
  comp_apply_path (F := F) (E₁ := E₁) (E₂ := E₂) (E₃ := E₃) (ψ := ψ) (φ := φ) (P := P)

/--
[id_apply](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Isogenies.lean)
-/
public abbrev Isogeny.id_apply
  {F : Type u} [Field F] [DecidableEq F]
  {_ : WeierstrassCurve.Affine F}
  {_ : WeierstrassCurve.Affine F}
  {_ : WeierstrassCurve.Affine F}
  {E : WeierstrassCurve.Affine F}
  {P : E.Point} :
  (Isogeny.id E) P = P :=
  id_apply_path (F := F) (E := E) (P := P)

/--
[v_cube_dvd_t_sq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Isogenies.lean)
-/
public abbrev IsogenyStandardForm.WithCurveData.v_cube_dvd_t_sq
  {F : Type u} [Field F]
  {α : WithCurveData F} :
  α.v³ ∣ α.t² :=
  v_cube_dvd_t_sq_path (F := F) (α := α)

/--
[t_sq_dvd_v_cube_f₁](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Isogenies.lean)

`t² ∣ v³·f₁`.
-/
public abbrev IsogenyStandardForm.WithCurveData.t_sq_dvd_v_cube_f₁
  {F : Type u} [Field F]
  (α : WithCurveData F) :
  α.t² ∣ α.v³ * α.f₁ :=
  t_sq_dvd_v_cube_f1_path (F := F) (α := α)

/--
[isRoot_t_of_isRoot_v](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Isogenies.lean)
-/
public abbrev IsogenyStandardForm.WithCurveData.isRoot_t_of_isRoot_v
  {F : Type u} [Field F]
  {α : WithCurveData F}
  {x₀ : F}
  (h_v : Polynomial.IsRoot α.v x₀) :
  Polynomial.IsRoot α.t x₀ :=
  isRoot_t_of_isRoot_v_path (h_v := h_v) (F := F) (α := α) (x₀ := x₀)

/--
[isRoot_v_of_isRoot_t](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Isogenies.lean)
-/
public abbrev IsogenyStandardForm.WithCurveData.isRoot_v_of_isRoot_t
  {F : Type u} [Field F]
  {α : WithCurveData F}
  {x₀ : F}
  (h_t : Polynomial.IsRoot α.t x₀) :
  Polynomial.IsRoot α.v x₀ :=
  isRoot_v_of_isRoot_t_path (h_t := h_t) (F := F) (α := α) (x₀ := x₀)

/--
[isRoot_v_iff_isRoot_t](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Isogenies.lean)
-/
public abbrev IsogenyStandardForm.WithCurveData.isRoot_v_iff_isRoot_t
  {F : Type u} [Field F]
  {α : WithCurveData F}
  {x₀ : F} :
  Polynomial.IsRoot α.v x₀ ↔ Polynomial.IsRoot α.t x₀ :=
  isRoot_v_iff_isRoot_t_path (F := F) (α := α) (x₀ := x₀)

/--
[not_in_kernel_of_v_ne_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Isogenies.lean)
-/
public abbrev Isogeny.not_in_kernel_of_v_ne_zero
  {F : Type u} [Field F] [DecidableEq F]
  {E₁ E₂ : WeierstrassCurve.Affine F}
  {α : Isogeny E₁ E₂}
  {p_rep : IsogenyRepresentation E₁ E₂ α}
  {x₀ y₀ : F}
  (_ : E₁.IsShortWeierstrass)
  (_ : E₂.IsShortWeierstrass)
  (h_pt : E₁.Nonsingular x₀ y₀)
  (h_v : eval x₀ p_rep.v ≠ 0) :
  α (WeierstrassCurve.Affine.Point.some x₀ y₀ h_pt) ≠ 0 :=
  not_in_kernel_of_v_ne_zero_path (h_pt := h_pt) (h_v := h_v) (F := F) (E₁ := E₁) (E₂ := E₂) (α := α) (p_rep := p_rep) (x₀ := x₀) (y₀ := y₀)

/--
[in_kernel_of_v_eq_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Isogenies.lean)
-/
public abbrev Isogeny.in_kernel_of_v_eq_zero
  {F : Type u} [Field F] [DecidableEq F]
  {E₁ E₂ : WeierstrassCurve.Affine F}
  {α : Isogeny E₁ E₂}
  {p_rep : IsogenyRepresentation E₁ E₂ α}
  {x₀ y₀ : F}
  (_ : E₁.IsShortWeierstrass)
  (_ : E₂.IsShortWeierstrass)
  (h_pt : E₁.Nonsingular x₀ y₀)
  (h_v : eval x₀ p_rep.v = 0) :
  α (WeierstrassCurve.Affine.Point.some x₀ y₀ h_pt) = 0 :=
  in_kernel_of_v_eq_zero_path (h_pt := h_pt) (h_v := h_v) (F := F) (E₁ := E₁) (E₂ := E₂) (α := α) (p_rep := p_rep) (x₀ := x₀) (y₀ := y₀)

/--
[kernel_iff_v_eq_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Isogenies.lean)
-/
public abbrev Isogeny.kernel_iff_v_eq_zero
  {F : Type u} [Field F] [DecidableEq F]
  {E₁ E₂ : WeierstrassCurve.Affine F}
  {α : Isogeny E₁ E₂}
  {p_rep : IsogenyRepresentation E₁ E₂ α}
  {x₀ y₀ : F}
  (_ : E₁.IsShortWeierstrass)
  (_ : E₂.IsShortWeierstrass)
  (h_pt : E₁.Nonsingular x₀ y₀) :
  α (WeierstrassCurve.Affine.Point.some x₀ y₀ h_pt) = 0 ↔ eval x₀ p_rep.v = 0 :=
  kernel_iff_v_eq_zero_path (h_pt := h_pt) (F := F) (E₁ := E₁) (E₂ := E₂) (α := α) (p_rep := p_rep) (x₀ := x₀) (y₀ := y₀)

/--
[finite_nonsingular_fibers](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Isogenies.lean)
-/
public abbrev Isogeny.finite_nonsingular_fibers
  {F : Type u} [Field F] [DecidableEq F]
  {E₁ : WeierstrassCurve.Affine F}
  {x₀ : F} :
  Set.Finite {y : F | E₁.Nonsingular x₀ y} :=
  finite_nonsingular_fibers_path (F := F) (E₁ := E₁) (x₀ := x₀)

/--
[pointToCoords_injective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Isogenies.lean)
-/
public abbrev Isogeny.pointToCoords_injective
  {F : Type u} [Field F] [DecidableEq F]
  {E₁ : WeierstrassCurve.Affine F} :
  Function.Injective (pointToCoords (E₁ := E₁)) :=
  pointToCoords_injective_path (F := F) (E₁ := E₁)

/--
[isogeny_kernel_finite_of_rep](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Isogenies.lean)
-/
public abbrev Isogeny.isogeny_kernel_finite_of_rep
  {F : Type u} [Field F] [DecidableEq F]
  {E₁ E₂ : WeierstrassCurve.Affine F}
  {α : Isogeny E₁ E₂}
  {p_rep : IsogenyRepresentation E₁ E₂ α}
  (_ : E₁.IsShortWeierstrass)
  (_ : E₂.IsShortWeierstrass) :
  Set.Finite {P : E₁.Point | α P = 0} :=
  isogeny_kernel_finite_of_rep_path (F := F) (E₁ := E₁) (E₂ := E₂) (α := α) (p_rep := p_rep)

/--
[eval](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Isogenies.lean)
-/
public abbrev eval_eq
  {k : Type u} [CommRing k]
  {a : k} :
  Polynomial.eval₂RingHom (algebraMap k k) a = Polynomial.evalRingHom a :=
  eval_eq_path (k := k) (a := a)

/--
[t_sq_dvd_v_cube_f](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Isogenies.lean)
-/
public abbrev t_sq_dvd_v_cube_f_eq
  {F : Type u} [Field F]
  {α : WithCurveData F} :
  α.t² ∣ α.v³ * α.f₁ :=
  t_sq_dvd_v_cube_f_eq_path (F := F) (α := α)

/--
[RationalMapTriple.isEquiv_refl](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Isogenies.lean)
-/
public abbrev isEquiv_refl_eq
  {k : Type u} [CommRing k]
  {f₁ f₂ : MvPolynomial (Fin 3) k}
  {t : RationalMapTriple f₁ f₂} :
  t.IsEquiv t :=
  isEquiv_refl_eq_path (k := k) (f₁ := f₁) (f₂ := f₂) (t := t)

/--
[RationalMapTriple.isEquiv_symm](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Isogenies.lean)
-/
public abbrev isEquiv_symm_eq
  {k : Type u} [CommRing k]
  {f₁ f₂ : MvPolynomial (Fin 3) k}
  {t₁ t₂ : RationalMapTriple f₁ f₂}
  (h : t₁.IsEquiv t₂) :
  t₂.IsEquiv t₁ :=
  isEquiv_symm_eq_path (h := h) (k := k) (f₁ := f₁) (f₂ := f₂) (t₁ := t₁) (t₂ := t₂)

/--
[RationalMapTriple.isEquiv_trans_of_prime](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Isogenies.lean)
-/
public abbrev isEquiv_trans_of_prime_eq
  {k : Type u} [CommRing k]
  {f₁ f₂ : MvPolynomial (Fin 3) k}
  {t₁ t₂ t₃ : RationalMapTriple f₁ f₂}
  (h_prime : (Ideal.span ({f₁} : Set (MvPolynomial (Fin 3) k))).IsPrime)
  (h_12 : t₁.IsEquiv t₂)
  (h_23 : t₂.IsEquiv t₃) :
  t₁.IsEquiv t₃ :=
  isEquiv_trans_of_prime_eq_path (h_prime := h_prime) (h_12 := h_12) (h_23 := h_23) (k := k) (f₁ := f₁) (f₂ := f₂) (t₁ := t₁) (t₂ := t₂) (t₃ := t₃)


-- created on 2026-10-23
-- updated on 2026-12-21
