module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.AlgebraicGeometryI.code.CanonicalDivisorDecomposition.Part4
open Ideal Module CanonicalSheafCurves
open CanonicalSheafCurves
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[globalRamification_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalDivisorDecomposition.lean)
-/
@[path]
private lemma main
  [CommRing R]
  [IsDedekindDomain R]
  {basePrimes : Finset (Ideal R)}
-- given
  (hmax : ∀ p ∈ basePrimes, p.IsMaximal)
  (hbot : ∀ p ∈ basePrimes, p ≠ ⊥) :
-- imply
  globalRamification S basePrimes hmax hbot = basePrimes.sum fun p => if h : p ∈ basePrimes then haveI : p.IsMaximal :=
-- proof
  hmax p h
    totalRamificationAt S p (hbot p h)
    else 0 := rfl


/--
[globalRamification_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalDivisorDecomposition.lean)
-/
public abbrev globalRamification_eq := @_root_.main

/--
[globalRamification_nonneg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalDivisorDecomposition.lean)
-/
@[path]
private lemma globalRamification_nonneg_path
  [CommRing R]
  [IsDedekindDomain R]
  {basePrimes : Finset (Ideal R)}
-- given
  (hmax : ∀ p ∈ basePrimes, p.IsMaximal)
  (hbot : ∀ p ∈ basePrimes, p ≠ ⊥) :
-- imply
  0 ≤ globalRamification S basePrimes hmax hbot := by
-- proof
  unfold globalRamification
  apply Finset.sum_nonneg
  intro p hp
  simp [hp]
  haveI : p.IsMaximal := hmax p hp
  exact totalRamificationAt_nonneg S (hbot p hp)


/--
[globalRamification_nonneg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalDivisorDecomposition.lean)
-/
public abbrev globalRamification_nonneg := @_root_.globalRamification_nonneg_path

/--
[CurveCovering.deg_R_nonneg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalDivisorDecomposition.lean)
-/
@[path]
private lemma deg_R_nonneg_path
  {f : CurveCovering} :
-- imply
  0 ≤ f.deg_R :=
-- proof
  globalRamification_nonneg_path f.S f.basePrimes f.h_max f.h_bot


/--
[CurveCovering.deg_R_nonneg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalDivisorDecomposition.lean)
-/
public abbrev CurveCovering.deg_R_nonneg := @_root_.deg_R_nonneg_path

/--
[CurveCovering.degK_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalDivisorDecomposition.lean)
-/
@[path]
private lemma degK_eq_path
  {f : CurveCovering} :
-- imply
  f.X.degK = f.n * f.Y.degK + f.deg_R := by
-- proof
  rw [f.h_degK_X_sum]
  have h_sum : f.basePrimes.sum f.localDegK_X =
    f.basePrimes.sum (fun p =>
      f.n * f.localDegK_Y p +
        (if h : p ∈ f.basePrimes then
          haveI : p.IsMaximal := f.h_max p h
          totalRamificationAt f.S p (f.h_bot p h)
        else 0)) := by
    apply Finset.sum_congr rfl
    intro p hp
    exact f.h_local_degree p hp
  rw [h_sum]
  rw [Finset.sum_add_distrib]
  have h_mul : f.basePrimes.sum (fun p => f.n * f.localDegK_Y p) =
    f.n * f.basePrimes.sum f.localDegK_Y := by
    rw [Finset.mul_sum]
  rw [h_mul]
  rw [← f.h_degK_Y_sum]
  rfl
section GenusFormula
variable (f : CurveCovering)


/--
[CurveCovering.degK_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalDivisorDecomposition.lean)
-/
public abbrev CurveCovering.degK_eq := @_root_.degK_eq_path

/--
[CurveCovering.riemann_hurwitz_genus](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalDivisorDecomposition.lean)
-/
@[path]
private lemma riemann_hurwitz_genus_path
  {f : CurveCovering} :
-- imply
  2 * f.X.g - 2 = f.n * (2 * f.Y.g - 2) + f.deg_R := by
-- proof
  have hX := deg_canonical_eq_2g_sub_2 f.X
  have hY := deg_canonical_eq_2g_sub_2 f.Y
  have hd := f.degK_eq
  rw [hX, hY] at hd
  linarith


/--
[CurveCovering.riemann_hurwitz_genus](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalDivisorDecomposition.lean)
-/
public abbrev CurveCovering.riemann_hurwitz_genus := @_root_.riemann_hurwitz_genus_path

/--
[CurveCovering.genus_lower_bound](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalDivisorDecomposition.lean)
-/
@[path]
private lemma genus_lower_bound_path
  {f : CurveCovering} :
-- imply
  f.X.g ≥ f.n * (f.Y.g - 1) + 1 := by
-- proof
  have hRH := f.riemann_hurwitz_genus
  have hR := f.deg_R_nonneg
  nlinarith


/--
[CurveCovering.genus_lower_bound](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalDivisorDecomposition.lean)
-/
public abbrev CurveCovering.genus_lower_bound := @_root_.genus_lower_bound_path

/--
[CurveCovering.deg_R_from_genera](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalDivisorDecomposition.lean)
-/
@[path]
private lemma deg_R_from_genera_path
  {f : CurveCovering} :
-- imply
  f.deg_R = 2 * f.X.g - 2 - f.n * (2 * f.Y.g - 2) := by
-- proof
  linarith [f.riemann_hurwitz_genus]


/--
[CurveCovering.deg_R_from_genera](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalDivisorDecomposition.lean)
-/
public abbrev CurveCovering.deg_R_from_genera := @_root_.deg_R_from_genera_path

/--
[CurveCovering.via_riemann_hurwitz](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalDivisorDecomposition.lean)
-/
@[path]
private lemma via_riemann_hurwitz_path
  {f : CurveCovering} :
-- imply
  2 * f.X.g - 2 = f.n * (2 * f.Y.g - 2) + f.deg_R :=
-- proof
  riemann_hurwitz_formula f.n f.X.g f.Y.g f.deg_R f.X.degK f.Y.degK
    (f.n * f.Y.degK)
    (deg_canonical_eq_2g_sub_2 f.X)
    (deg_canonical_eq_2g_sub_2 f.Y)
    rfl
    f.degK_eq
end GenusFormula
section Etale
variable (f : CurveCovering)


/--
[CurveCovering.via_riemann_hurwitz](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalDivisorDecomposition.lean)
-/
public abbrev CurveCovering.via_riemann_hurwitz := @_root_.via_riemann_hurwitz_path

/--
[CurveCovering.etale_genus](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalDivisorDecomposition.lean)
-/
@[path]
private lemma etale_genus_path
  {f : CurveCovering}
-- given
  (h : f.deg_R = 0) :
-- imply
  2 * f.X.g - 2 = f.n * (2 * f.Y.g - 2) := by
-- proof
  linarith [f.riemann_hurwitz_genus]


/--
[CurveCovering.etale_genus](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalDivisorDecomposition.lean)
-/
public abbrev CurveCovering.etale_genus := @_root_.etale_genus_path

/--
[CurveCovering.etale_genus_exact](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalDivisorDecomposition.lean)
-/
@[path]
private lemma etale_genus_exact_path
  {f : CurveCovering}
-- given
  (h : f.deg_R = 0) :
-- imply
  f.X.g = f.n * (f.Y.g - 1) + 1 := by
-- proof
  have h1 := f.etale_genus h
  nlinarith


/--
[CurveCovering.etale_genus_exact](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalDivisorDecomposition.lean)
-/
public abbrev CurveCovering.etale_genus_exact := @_root_.etale_genus_exact_path

/--
[CurveCovering.etale_double_cover_genus](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalDivisorDecomposition.lean)
-/
@[path]
private lemma etale_double_cover_genus_path
  {f : CurveCovering}
-- given
  (h_etale : f.deg_R = 0)
  (h_double : f.n = 2) :
-- imply
  f.X.g = 2 * f.Y.g - 1 := by
-- proof
  have h1 := f.etale_genus_exact h_etale
  rw [h_double] at h1
  linarith
end Etale
section Specializations


/--
[CurveCovering.etale_double_cover_genus](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalDivisorDecomposition.lean)
-/
public abbrev CurveCovering.etale_double_cover_genus := @_root_.etale_double_cover_genus_path

/--
[hyperelliptic_identity](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalDivisorDecomposition.lean)
-/
@[path]
private lemma hyperelliptic_identity_path
  {g : ℤ} :
-- imply
  2 * g - 2 = 2 * (2 * 0 - 2) + (2 * g + 2) := by
-- proof
ring


/--
[hyperelliptic_identity](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalDivisorDecomposition.lean)
-/
public abbrev hyperelliptic_identity := @_root_.hyperelliptic_identity_path

/--
[CurveCovering.ellipticIdentity_deg_R](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalDivisorDecomposition.lean)
-/
@[path]
private lemma ellipticIdentity_deg_R_path
-- imply
  CurveCovering.ellipticIdentity.deg_R = 0 := by
-- proof
  unfold CurveCovering.deg_R globalRamification CurveCovering.ellipticIdentity
  simp


/--
[CurveCovering.ellipticIdentity_deg_R](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalDivisorDecomposition.lean)
-/
public abbrev CurveCovering.ellipticIdentity_deg_R := @_root_.ellipticIdentity_deg_R_path

/--
[CurveCovering.ellipticIdentity_degK_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalDivisorDecomposition.lean)
-/
@[path]
private lemma ellipticIdentity_degK_eq_path
-- imply
  CurveCovering.ellipticIdentity.X.degK = CurveCovering.ellipticIdentity.n * CurveCovering.ellipticIdentity.Y.degK + CurveCovering.ellipticIdentity.deg_R :=
-- proof
  CurveCovering.ellipticIdentity.degK_eq


/--
[CurveCovering.ellipticIdentity_degK_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalDivisorDecomposition.lean)
-/
public abbrev CurveCovering.ellipticIdentity_degK_eq := @_root_.ellipticIdentity_degK_eq_path

/--
[CurveCovering.ellipticIdentity_rh_genus](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalDivisorDecomposition.lean)
-/
@[path]
private lemma ellipticIdentity_rh_genus_path
-- imply
  2 * CurveCovering.ellipticIdentity.X.g - 2 = CurveCovering.ellipticIdentity.n * (2 * CurveCovering.ellipticIdentity.Y.g - 2) + CurveCovering.ellipticIdentity.deg_R :=
-- proof
  CurveCovering.ellipticIdentity.riemann_hurwitz_genus


/--
[CurveCovering.ellipticIdentity_rh_genus](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalDivisorDecomposition.lean)
-/
public abbrev CurveCovering.ellipticIdentity_rh_genus := @_root_.ellipticIdentity_rh_genus_path

/--
[CurveCovering.ellipticIdentity_genus_bound](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalDivisorDecomposition.lean)
-/
@[path]
private lemma ellipticIdentity_genus_bound_path
-- imply
  CurveCovering.ellipticIdentity.X.g ≥ CurveCovering.ellipticIdentity.n * (CurveCovering.ellipticIdentity.Y.g - 1) + 1 :=
-- proof
  CurveCovering.ellipticIdentity.genus_lower_bound


/--
[CurveCovering.ellipticIdentity_genus_bound](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalDivisorDecomposition.lean)
-/
public abbrev CurveCovering.ellipticIdentity_genus_bound := @_root_.ellipticIdentity_genus_bound_path

/--
[CurveCovering.ellipticIdentity_values](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalDivisorDecomposition.lean)
-/
@[path]
private lemma ellipticIdentity_values_path
-- imply
  CurveCovering.ellipticIdentity.X.g = 1 ∧ CurveCovering.ellipticIdentity.Y.g = 1 ∧ CurveCovering.ellipticIdentity.n = 1 ∧ CurveCovering.ellipticIdentity.deg_R = 0 := by
-- proof
  refine ⟨rfl, rfl, rfl, ?_⟩
  exact ellipticIdentity_deg_R_path


/--
[CurveCovering.ellipticIdentity_values](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalDivisorDecomposition.lean)
-/
public abbrev CurveCovering.ellipticIdentity_values := @_root_.ellipticIdentity_values_path

/--
[CurveCovering.identityCovering_deg_R](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalDivisorDecomposition.lean)
-/
@[path]
private lemma identityCovering_deg_R_path
  {C : SmoothCompleteCurve}
  {p : Ideal ℤ}
-- given
  (hp_max : p.IsMaximal)
  (hp_bot : p ≠ ⊥)
  (h_totalRam : totalRamificationAt ℤ p hp_bot = 0) :
-- imply
  (CurveCovering.identityCovering C p hp_max hp_bot h_totalRam).deg_R = 0 := by
-- proof
  unfold CurveCovering.deg_R globalRamification CurveCovering.identityCovering
  simp [h_totalRam]


/--
[CurveCovering.identityCovering_deg_R](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalDivisorDecomposition.lean)
-/
public abbrev CurveCovering.identityCovering_deg_R := @_root_.identityCovering_deg_R_path

/--
[CurveCovering.identityCovering_rh_genus](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalDivisorDecomposition.lean)
-/
@[path]
private lemma identityCovering_rh_genus_path
  {C : SmoothCompleteCurve}
  {p : Ideal ℤ}
-- given
  (hp_max : p.IsMaximal)
  (hp_bot : p ≠ ⊥)
  (h_totalRam : totalRamificationAt ℤ p hp_bot = 0) :
-- imply
  2 * C.g - 2 = 1 * (2 * C.g - 2) + (CurveCovering.identityCovering C p hp_max hp_bot h_totalRam).deg_R :=
-- proof
  (CurveCovering.identityCovering C p hp_max hp_bot h_totalRam).riemann_hurwitz_genus
section DirectCovering


/--
[CurveCovering.identityCovering_rh_genus](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalDivisorDecomposition.lean)
-/
public abbrev CurveCovering.identityCovering_rh_genus := @_root_.identityCovering_rh_genus_path

/--
[CurveCoveringDirect.deg_R_nonneg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalDivisorDecomposition.lean)
-/
@[path]
private lemma deg_R_nonneg_path2
  {f : CurveCoveringDirect} :
-- imply
  0 ≤ f.deg_R :=
-- proof
  globalRamification_nonneg_path f.S f.basePrimes f.h_max f.h_bot


/--
[CurveCoveringDirect.deg_R_nonneg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalDivisorDecomposition.lean)
-/
public abbrev CurveCoveringDirect.deg_R_nonneg := @_root_.deg_R_nonneg_path2

/--
[CurveCoveringDirect.degK_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalDivisorDecomposition.lean)
-/
@[path]
private lemma degK_eq_path2
  {f : CurveCoveringDirect} :
-- imply
  f.X.degK = f.n * f.Y.degK + f.deg_R :=
-- proof
  f.h_degK_formula


/--
[CurveCoveringDirect.degK_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalDivisorDecomposition.lean)
-/
public abbrev CurveCoveringDirect.degK_eq := @_root_.degK_eq_path2

/--
[CurveCoveringDirect.riemann_hurwitz_genus](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalDivisorDecomposition.lean)
-/
@[path]
private lemma riemann_hurwitz_genus_path2
  {f : CurveCoveringDirect} :
-- imply
  2 * f.X.g - 2 = f.n * (2 * f.Y.g - 2) + f.deg_R := by
-- proof
  have hX := deg_canonical_eq_2g_sub_2 f.X
  have hY := deg_canonical_eq_2g_sub_2 f.Y
  have hF := f.degK_eq
  rw [hX, hY] at hF
  linarith


/--
[CurveCoveringDirect.riemann_hurwitz_genus](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalDivisorDecomposition.lean)
-/
public abbrev CurveCoveringDirect.riemann_hurwitz_genus := @_root_.riemann_hurwitz_genus_path2

/--
[CurveCoveringDirect.deg_R_from_genera](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalDivisorDecomposition.lean)
-/
@[path]
private lemma deg_R_from_genera_path2
  {f : CurveCoveringDirect} :
-- imply
  f.deg_R = 2 * f.X.g - 2 - f.n * (2 * f.Y.g - 2) := by
-- proof
  linarith [f.riemann_hurwitz_genus]


/--
[CurveCoveringDirect.deg_R_from_genera](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalDivisorDecomposition.lean)
-/
public abbrev CurveCoveringDirect.deg_R_from_genera := @_root_.deg_R_from_genera_path2

/--
[CurveCoveringDirect.genus_lower_bound](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalDivisorDecomposition.lean)
-/
@[path]
private lemma genus_lower_bound_path2
  {f : CurveCoveringDirect} :
-- imply
  f.X.g ≥ f.n * (f.Y.g - 1) + 1 := by
-- proof
  nlinarith [f.riemann_hurwitz_genus, f.deg_R_nonneg, f.h_n_pos]


/--
[CurveCoveringDirect.genus_lower_bound](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalDivisorDecomposition.lean)
-/
public abbrev CurveCoveringDirect.genus_lower_bound := @_root_.genus_lower_bound_path2

/--
[CurveCoveringDirect.etale_genus_exact](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalDivisorDecomposition.lean)
-/
@[path]
private lemma etale_genus_exact_path2
  {f : CurveCoveringDirect}
-- given
  (h : f.deg_R = 0) :
-- imply
  f.X.g = f.n * (f.Y.g - 1) + 1 := by
-- proof
  nlinarith [f.riemann_hurwitz_genus]


/--
[CurveCoveringDirect.etale_genus_exact](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalDivisorDecomposition.lean)
-/
public abbrev CurveCoveringDirect.etale_genus_exact := @_root_.etale_genus_exact_path2

/--
[CurveCoveringDirect.etale_double_cover_genus](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CanonicalDivisorDecomposition.lean)
-/
@[path]
private lemma etale_double_cover_genus_path2
  {f : CurveCoveringDirect}
-- given
  (h_etale : f.deg_R = 0)
  (h_double : f.n = 2) :
-- imply
  f.X.g = 2 * f.Y.g - 1 := by
-- proof
  have h1 := f.etale_genus_exact h_etale
  rw [h_double] at h1
  linarith


-- created on 2026-10-23
-- updated on 2026-12-30