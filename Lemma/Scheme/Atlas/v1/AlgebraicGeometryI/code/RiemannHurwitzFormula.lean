module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Theorem.v1.Atlas.AlgebraicGeometryI.code.RiemannHurwitzFormula
open Ideal Module RiemannHurwitzFormula
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[DVR_ef_eq_degree](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzFormula.lean)
-/
@[path]
private lemma main
  [CommRing R]
  [IsDomain R]
  [IsDiscreteValuationRing R]
  [CommRing S]
  [IsDomain S]
  [IsDiscreteValuationRing S]
  [Algebra R S]
  {K L : Type*}
  [Field K]
  [Field L]
  [Algebra R K]
  [IsFractionRing R K]
  [Algebra S L]
  [IsFractionRing S L]
  [Algebra K L]
  [Algebra R L]
  [IsScalarTower R S L]
  [IsScalarTower R K L]
  [Module.Finite R S]
  [IsDedekindDomain R]
  [IsDedekindDomain S]
-- given
  (hp0 : IsLocalRing.maximalIdeal R ≠ ⊥) :
-- imply
  DVRRamificationIndex (R := R) (S := S) * inertiaDeg (IsLocalRing.maximalIdeal R) (IsLocalRing.maximalIdeal S) = finrank K L :=
-- proof
  ramificationIdx_mul_inertiaDeg_of_isLocalRing S K L hp0


/--
[DVR_ef_eq_degree](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzFormula.lean)
-/
public abbrev RiemannHurwitzFormula.DVR_ef_eq_degree := @_root_.main


/--
[DVR_unramified_inertiaDeg_eq_degree](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzFormula.lean)
-/
@[path]
private lemma DVR_unramified_inertiaDeg_eq_degree_path
  [CommRing R]
  [IsDomain R]
  [IsDiscreteValuationRing R]
  [CommRing S]
  [IsDomain S]
  [IsDiscreteValuationRing S]
  [Algebra R S]
  {K L : Type*}
  [Field K]
  [Field L]
  [Algebra R K]
  [IsFractionRing R K]
  [Algebra S L]
  [IsFractionRing S L]
  [Algebra K L]
  [Algebra R L]
  [IsScalarTower R S L]
  [IsScalarTower R K L]
  [Module.Finite R S]
  [IsDedekindDomain R]
  [IsDedekindDomain S]
-- given
  (hp0 : IsLocalRing.maximalIdeal R ≠ ⊥)
  (hunr : DVRIsUnramified (R := R) (S := S)) :
-- imply
  inertiaDeg (IsLocalRing.maximalIdeal R) (IsLocalRing.maximalIdeal S) = finrank K L := by
-- proof
  have h := ramificationIdx_mul_inertiaDeg_of_isLocalRing S K L hp0
  unfold DVRIsUnramified DVRRamificationIndex at hunr
  rwa [hunr, one_mul] at h


/--
[DVR_unramified_inertiaDeg_eq_degree](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzFormula.lean)
-/
public abbrev RiemannHurwitzFormula.DVR_unramified_inertiaDeg_eq_degree := @_root_.DVR_unramified_inertiaDeg_eq_degree_path


/--
[DVR_ramification_contribution_nonneg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzFormula.lean)
-/
@[path]
private lemma DVR_ramification_contribution_nonneg_path
  [CommRing R]
  [IsDomain R]
  [IsDiscreteValuationRing R]
  [CommRing S]
  [IsDomain S]
  [IsDiscreteValuationRing S]
  [Algebra R S]
  [IsDedekindDomain R]
  [IsDedekindDomain S]
  [NoZeroSMulDivisors R S]
  [(IsLocalRing.maximalIdeal R).IsMaximal]
  [(IsLocalRing.maximalIdeal S).IsPrime]
  [(IsLocalRing.maximalIdeal S).LiesOver (IsLocalRing.maximalIdeal R)]
-- given
  (hp0 : IsLocalRing.maximalIdeal R ≠ ⊥) :
-- imply
  0 ≤ (DVRRamificationIndex (R := R) (S := S) : ℤ) - 1 := by
-- proof
  unfold DVRRamificationIndex
  have := IsDedekindDomain.ramificationIdx_ne_zero_of_liesOver
    (IsLocalRing.maximalIdeal S) hp0 (p := IsLocalRing.maximalIdeal R)
  omega
section RamificationDivisorDegree
variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  (S : Type*) [CommRing S] [IsDedekindDomain S] [Algebra R S]
  [NoZeroSMulDivisors R S]

end RiemannHurwitzFormula


/--
[DVR_ramification_contribution_nonneg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzFormula.lean)
-/
public abbrev RiemannHurwitzFormula.DVR_ramification_contribution_nonneg := @_root_.DVR_ramification_contribution_nonneg_path


/--
[ramificationDivisorDegreeAt_nonneg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzFormula.lean)
-/
@[path]
private lemma ramificationDivisorDegreeAt_nonneg_path
  [CommRing R]
  [IsDedekindDomain R]
  {p : Ideal R}
  [p.IsMaximal]
-- given
  (hp0 : p ≠ ⊥) :
-- imply
  0 ≤ ramificationDivisorDegreeAt S p hp0 := by
-- proof
  unfold ramificationDivisorDegreeAt
  apply Finset.sum_nonneg
  intro P hP
  have : P.IsPrime := ((mem_primesOverFinset_iff hp0 S).mp hP).1
  have : P.LiesOver p := ((mem_primesOverFinset_iff hp0 S).mp hP).2
  have := IsDedekindDomain.ramificationIdx_ne_zero_of_liesOver P hp0
  omega


/--
[ramificationDivisorDegreeAt_nonneg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzFormula.lean)
-/
public abbrev RiemannHurwitzFormula.RiemannHurwitzFormula.ramificationDivisorDegreeAt_nonneg := @_root_.ramificationDivisorDegreeAt_nonneg_path


/--
[ramificationDivisorDegreeAt_le_finrank](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzFormula.lean)
-/
@[path]
private lemma ramificationDivisorDegreeAt_le_finrank_path
  [CommRing R]
  [IsDedekindDomain R]
  {K L : Type*}
  [Field K]
  [Field L]
  [Algebra R K]
  [IsFractionRing R K]
  [Algebra S L]
  [IsFractionRing S L]
  [Algebra K L]
  [Algebra R L]
  [IsScalarTower R S L]
  [IsScalarTower R K L]
  [Module.Finite R S]
  {p : Ideal R}
  [p.IsMaximal]
-- given
  (hp0 : p ≠ ⊥) :
-- imply
  ramificationDivisorDegreeAt S p hp0 ≤ finrank K L := by
-- proof
  unfold ramificationDivisorDegreeAt
  have hfund := sum_ramification_inertia S K L hp0
  calc ∑ P ∈ primesOverFinset p S,
    ((p.ramificationIdx P : ℤ) - 1)
    ≤ ∑ P ∈ primesOverFinset p S,
      (p.ramificationIdx P : ℤ) := by
        apply Finset.sum_le_sum; intro P _; omega
    _ ≤ ∑ P ∈ primesOverFinset p S,
      ((p.ramificationIdx P * inertiaDeg p P : ℕ) : ℤ) := by
      apply Finset.sum_le_sum
      intro P hP
      have : P.IsPrime := ((mem_primesOverFinset_iff hp0 S).mp hP).1
      have : P.LiesOver p := ((mem_primesOverFinset_iff hp0 S).mp hP).2
      exact_mod_cast Nat.le_mul_of_pos_right _ (inertiaDeg_pos p P)
    _ = (finrank K L : ℤ) := by exact_mod_cast hfund


/--
[ramificationDivisorDegreeAt_le_finrank](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzFormula.lean)
-/
public abbrev RiemannHurwitzFormula.RiemannHurwitzFormula.ramificationDivisorDegreeAt_le_finrank := @_root_.ramificationDivisorDegreeAt_le_finrank_path


/--
[ramificationDivisorDegreeAt_eq_zero_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzFormula.lean)
-/
@[path]
private lemma ramificationDivisorDegreeAt_eq_zero_iff_path
  [CommRing R]
  [IsDedekindDomain R]
  {p : Ideal R}
  [p.IsMaximal]
-- given
  (hp0 : p ≠ ⊥) :
-- imply
  ramificationDivisorDegreeAt S p hp0 = 0 ↔ ∀ P ∈ primesOverFinset p S, p.ramificationIdx P = 1 := by
-- proof
  unfold ramificationDivisorDegreeAt
  rw [Finset.sum_eq_zero_iff_of_nonneg]
  · constructor
    · intro h P hP
      have := h P hP
      have : P.IsPrime := ((mem_primesOverFinset_iff hp0 S).mp hP).1
      have : P.LiesOver p := ((mem_primesOverFinset_iff hp0 S).mp hP).2
      have := IsDedekindDomain.ramificationIdx_ne_zero_of_liesOver P hp0
      omega
    · intro h P hP
      simp [h P hP]
  · intro P hP
    have : P.IsPrime := ((mem_primesOverFinset_iff hp0 S).mp hP).1
    have : P.LiesOver p := ((mem_primesOverFinset_iff hp0 S).mp hP).2
    have := IsDedekindDomain.ramificationIdx_ne_zero_of_liesOver P hp0
    omega


/--
[ramificationDivisorDegreeAt_eq_zero_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzFormula.lean)
-/
public abbrev RiemannHurwitzFormula.RiemannHurwitzFormula.ramificationDivisorDegreeAt_eq_zero_iff := @_root_.ramificationDivisorDegreeAt_eq_zero_iff_path


/--
[riemann_hurwitz_canonical_decomp](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzFormula.lean)
-/
@[path]
private lemma riemann_hurwitz_canonical_decomp_path
  {f : CurveMorphismData}
  {deg_fKY : ℤ}
-- given
  (h_pullback : deg_fKY = f.degree * f.deg_KY)
  (h_canonical : f.deg_KX = deg_fKY + f.deg_R) :
-- imply
  f.deg_KX = f.degree * f.deg_KY + f.deg_R := by
-- proof
  linarith


/--
[riemann_hurwitz_canonical_decomp](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzFormula.lean)
-/
public abbrev RiemannHurwitzFormula.RiemannHurwitzFormula.riemann_hurwitz_canonical_decomp := @_root_.riemann_hurwitz_canonical_decomp_path


/--
[riemann_hurwitz_degree_corollary](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzFormula.lean)
-/
@[path]
private lemma riemann_hurwitz_degree_corollary_path
  {f : CurveCovering} :
-- imply
  f.X.degK = f.n * f.Y.degK + f.deg_R :=
-- proof
  f.degK_eq


/--
[riemann_hurwitz_degree_corollary](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzFormula.lean)
-/
public abbrev RiemannHurwitzFormula.RiemannHurwitzFormula.riemann_hurwitz_degree_corollary := @_root_.riemann_hurwitz_degree_corollary_path


/--
[riemann_hurwitz_genus_from_data](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzFormula.lean)
-/
@[path]
private lemma riemann_hurwitz_genus_from_data_path
  {f : CurveMorphismData}
  {g_X g_Y : ℤ}
-- given
  (h_gX : f.deg_KX = 2 * g_X - 2)
  (h_gY : f.deg_KY = 2 * g_Y - 2)
  (h_decomp : f.deg_KX = f.degree * f.deg_KY + f.deg_R) :
-- imply
  2 * g_X - 2 = f.degree * (2 * g_Y - 2) + f.deg_R := by
-- proof
  rw [← h_gX, ← h_gY]; exact h_decomp


/--
[riemann_hurwitz_genus_from_data](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzFormula.lean)
-/
public abbrev RiemannHurwitzFormula.RiemannHurwitzFormula.riemann_hurwitz_genus_from_data := @_root_.riemann_hurwitz_genus_from_data_path


/--
[riemann_hurwitz_genus_lower_bound](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzFormula.lean)
-/
@[path]
private lemma riemann_hurwitz_genus_lower_bound_path
  {f : CurveMorphismData}
  {g_X g_Y : ℤ}
-- given
  (h_gX : f.deg_KX = 2 * g_X - 2)
  (h_gY : f.deg_KY = 2 * g_Y - 2)
  (h_decomp : f.deg_KX = f.degree * f.deg_KY + f.deg_R) :
-- imply
  2 * g_X - 2 ≥ f.degree * (2 * g_Y - 2) := by
-- proof
  have := riemann_hurwitz_genus_from_data_path f g_X g_Y h_gX h_gY h_decomp
  linarith [f.h_deg_R_nonneg]


/--
[riemann_hurwitz_genus_lower_bound](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzFormula.lean)
-/
public abbrev RiemannHurwitzFormula.RiemannHurwitzFormula.riemann_hurwitz_genus_lower_bound := @_root_.riemann_hurwitz_genus_lower_bound_path


/--
[riemann_hurwitz_ramification_determines_genus](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzFormula.lean)
-/
@[path]
private lemma riemann_hurwitz_ramification_determines_genus_path
  {f : CurveMorphismData}
-- given
  (h_decomp : f.deg_KX = f.degree * f.deg_KY + f.deg_R) :
-- imply
  f.deg_R = f.deg_KX - f.degree * f.deg_KY := by
-- proof
  linarith [h_decomp]


/--
[riemann_hurwitz_ramification_determines_genus](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzFormula.lean)
-/
public abbrev RiemannHurwitzFormula.RiemannHurwitzFormula.riemann_hurwitz_ramification_determines_genus := @_root_.riemann_hurwitz_ramification_determines_genus_path


/--
[riemann_hurwitz_P1_target](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzFormula.lean)
-/
@[path]
private lemma riemann_hurwitz_P1_target_path
  {n deg_KX deg_R : ℤ}
-- given
  (h_nonneg : 0 ≤ deg_R)
  (h_pos : 0 < n)
  (h_formula : deg_KX = -2 * n + deg_R) :
-- imply
  (CurveMorphismData.toP1 n deg_KX deg_R h_nonneg h_pos).deg_KX = -2 * (CurveMorphismData.toP1 n deg_KX deg_R h_nonneg h_pos).degree + (CurveMorphismData.toP1 n deg_KX deg_R h_nonneg h_pos).deg_R := by
-- proof
  simp [CurveMorphismData.toP1]
  linarith


/--
[riemann_hurwitz_P1_target](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzFormula.lean)
-/
public abbrev RiemannHurwitzFormula.RiemannHurwitzFormula.riemann_hurwitz_P1_target := @_root_.riemann_hurwitz_P1_target_path


/--
[riemann_hurwitz_P1_genus](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzFormula.lean)
-/
@[path]
private lemma riemann_hurwitz_P1_genus_path
  {n g deg_R : ℤ}
-- given
  (h_RH : 2 * g - 2 = -2 * n + deg_R) :
-- imply
  deg_R = 2 * g + 2 * n - 2 := by
-- proof
linarith


/--
[riemann_hurwitz_P1_genus](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzFormula.lean)
-/
public abbrev RiemannHurwitzFormula.RiemannHurwitzFormula.riemann_hurwitz_P1_genus := @_root_.riemann_hurwitz_P1_genus_path


/--
[totally_ramified_P1_genus](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzFormula.lean)
-/
@[path]
private lemma totally_ramified_P1_genus_path
  {n g r : ℤ}
-- given
  (h_RH : 2 * g - 2 = -2 * n + r * (n - 1)) :
-- imply
  2 * g = r * (n - 1) - 2 * n + 2 := by
-- proof
linarith
section EllipticCurveExample

end RiemannHurwitzFormula


/--
[totally_ramified_P1_genus](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzFormula.lean)
-/
public abbrev RiemannHurwitzFormula.RiemannHurwitzFormula.totally_ramified_P1_genus := @_root_.totally_ramified_P1_genus_path


/--
[elliptic_curve_canonical_degree_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzFormula.lean)
-/
@[path]
private lemma elliptic_curve_canonical_degree_zero_path
-- imply
  let n : ℤ := 2 let num_ram : ℤ := 4 let e : ℤ := 2 let deg_R := num_ram * (e - 1) let deg_KP1 : ℤ := -2 n * deg_KP1 + deg_R = 0 := by
-- proof
norm_num


/--
[elliptic_curve_canonical_degree_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzFormula.lean)
-/
public abbrev RiemannHurwitzFormula.RiemannHurwitzFormula.RiemannHurwitzFormula.elliptic_curve_canonical_degree_zero := @_root_.elliptic_curve_canonical_degree_zero_path


/--
[elliptic_curve_genus_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzFormula.lean)
-/
@[path]
private lemma elliptic_curve_genus_one_path
-- imply
  let n : ℤ := 2 let deg_R : ℤ := 4 * (2 - 1) let g : ℤ := 1 2 * g - 2 = n * (-2) + deg_R := by
-- proof
norm_num


/--
[elliptic_curve_genus_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzFormula.lean)
-/
public abbrev RiemannHurwitzFormula.RiemannHurwitzFormula.RiemannHurwitzFormula.elliptic_curve_genus_one := @_root_.elliptic_curve_genus_one_path


/--
[ellipticCurveP1_satisfies_RH](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzFormula.lean)
-/
@[path]
private lemma ellipticCurveP1_satisfies_RH_path
-- imply
  ellipticCurveP1Data.deg_KX = ellipticCurveP1Data.degree * ellipticCurveP1Data.deg_KY + ellipticCurveP1Data.deg_R := by
-- proof
  simp [ellipticCurveP1Data]


/--
[ellipticCurveP1_satisfies_RH](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzFormula.lean)
-/
public abbrev RiemannHurwitzFormula.RiemannHurwitzFormula.RiemannHurwitzFormula.ellipticCurveP1_satisfies_RH := @_root_.ellipticCurveP1_satisfies_RH_path


/--
[ellipticCurve_genus_from_canonical](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzFormula.lean)
-/
@[path]
private lemma ellipticCurve_genus_from_canonical_path
-- imply
  (0 : ℤ) = 2 * 1 - 2 := by
-- proof
norm_num
section Hyperelliptic

end RiemannHurwitzFormula


/--
[ellipticCurve_genus_from_canonical](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzFormula.lean)
-/
public abbrev RiemannHurwitzFormula.RiemannHurwitzFormula.RiemannHurwitzFormula.ellipticCurve_genus_from_canonical := @_root_.ellipticCurve_genus_from_canonical_path


/--
[hyperelliptic_branch_points_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzFormula.lean)
-/
@[path]
private lemma hyperelliptic_branch_points_eq_path
  {g : ℤ}
  {b : ℤ}
-- given
  (h_RH : 2 * g - 2 = 2 * (-2 : ℤ) + b) :
-- imply
  b = 2 * g + 2 := by
-- proof
linarith


/--
[hyperelliptic_branch_points_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzFormula.lean)
-/
public abbrev RiemannHurwitzFormula.RiemannHurwitzFormula.RiemannHurwitzFormula.RiemannHurwitzFormula.hyperelliptic_branch_points_eq := @_root_.hyperelliptic_branch_points_eq_path


/--
[hyperellipticData_satisfies_RH](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzFormula.lean)
-/
@[path]
private lemma hyperellipticData_satisfies_RH_path
  {g : ℤ}
-- given
  (hg : 0 ≤ 2 * g + 2) :
-- imply
  (hyperellipticData g hg).deg_KX = (hyperellipticData g hg).degree * (hyperellipticData g hg).deg_KY + (hyperellipticData g hg).deg_R := by
-- proof
  simp [hyperellipticData]
  ring


/--
[hyperellipticData_satisfies_RH](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzFormula.lean)
-/
public abbrev RiemannHurwitzFormula.RiemannHurwitzFormula.RiemannHurwitzFormula.RiemannHurwitzFormula.hyperellipticData_satisfies_RH := @_root_.hyperellipticData_satisfies_RH_path


/--
[riemann_hurwitz_arithmetic_genus_constraint](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzFormula.lean)
-/
@[path]
private lemma riemann_hurwitz_arithmetic_genus_constraint_path
  {g_X g_Y : ℕ}
  {n deg_R : ℤ}
-- given
  (h_formula : 2 * (g_X : ℤ) - 2 = n * (2 * (g_Y : ℤ) - 2) + deg_R) :
-- imply
  deg_R = 2 * (g_X : ℤ) - 2 - n * (2 * (g_Y : ℤ) - 2) := by
-- proof
linarith


/--
[riemann_hurwitz_arithmetic_genus_constraint](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzFormula.lean)
-/
public abbrev RiemannHurwitzFormula.RiemannHurwitzFormula.RiemannHurwitzFormula.RiemannHurwitzFormula.riemann_hurwitz_arithmetic_genus_constraint := @_root_.riemann_hurwitz_arithmetic_genus_constraint_path


/--
[riemann_hurwitz_genus_growth](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzFormula.lean)
-/
@[path]
private lemma riemann_hurwitz_genus_growth_path
  {g_X g_Y : ℤ}
  {n deg_R : ℤ}
-- given
  (hR : 0 ≤ deg_R)
  (h_formula : 2 * g_X - 2 = n * (2 * g_Y - 2) + deg_R) :
-- imply
  g_X ≥ n * (g_Y - 1) + 1 := by
-- proof
linarith


/--
[riemann_hurwitz_genus_growth](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzFormula.lean)
-/
public abbrev RiemannHurwitzFormula.RiemannHurwitzFormula.RiemannHurwitzFormula.RiemannHurwitzFormula.riemann_hurwitz_genus_growth := @_root_.riemann_hurwitz_genus_growth_path


/--
[riemann_hurwitz_isomorphism_genus](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzFormula.lean)
-/
@[path]
private lemma riemann_hurwitz_isomorphism_genus_path
  {g_X g_Y : ℤ}
-- given
  (h_formula : 2 * g_X - 2 = 1 * (2 * g_Y - 2) + 0) :
-- imply
  g_X = g_Y := by
-- proof
linarith


/--
[riemann_hurwitz_isomorphism_genus](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzFormula.lean)
-/
public abbrev RiemannHurwitzFormula.RiemannHurwitzFormula.RiemannHurwitzFormula.RiemannHurwitzFormula.riemann_hurwitz_isomorphism_genus := @_root_.riemann_hurwitz_isomorphism_genus_path


/--
[riemann_hurwitz_etale_genus](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/RiemannHurwitzFormula.lean)
-/
@[path]
private lemma riemann_hurwitz_etale_genus_path
  {g_X g_Y n : ℤ}
-- given
  (h_formula : 2 * g_X - 2 = n * (2 * g_Y - 2) + 0) :
-- imply
  g_X = n * g_Y - n + 1 := by
-- proof
linarith


-- created on 2026-10-23
-- updated on 2026-12-30