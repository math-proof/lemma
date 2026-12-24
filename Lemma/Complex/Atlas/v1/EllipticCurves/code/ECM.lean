module
public import Def.v1.Atlas.EllipticCurves.code.ECM.Part2
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[shortWeierstrass_Δ](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECM.lean)

`-16 (4 a³ + 27 b²)`.
-/
@[path]
private lemma main
  [CommRing R]
-- given
  (a b : R) :
-- imply
  (shortWeierstrass a b).Δ = -16 * ecmDiscriminant a b := by
-- proof
  simp only [shortWeierstrass, ecmDiscriminant, WeierstrassCurve.Δ,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

/--
[ECMCurveParams.point_on_curve](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECM.lean)
-/
@[path]
private lemma point_on_curve_path
  {p_params : ECMCurveParams} :
-- imply
  WeierstrassCurve.Affine.Equation p_params.curve p_params.x₀ p_params.y₀ := by
-- proof
  unfold WeierstrassCurve.Affine.Equation Polynomial.evalEval
  simp only [ECMCurveParams.curve, shortWeierstrass, ECMCurveParams.b,
    WeierstrassCurve.Affine.polynomial, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
  ring

/--
[ecmSmoothExponent_bound_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECM.lean)
-/
@[path]
private lemma ecmSmoothExponent_bound_le_path
  {ℓ M : ℕ}
-- given
  (h_l : ℓ > 1) :
-- imply
  ℓ ^ (ecmSmoothExponent ℓ M - 1) ≤ (Nat.sqrt M + 1)² := by
-- proof
  simp only [ecmSmoothExponent, Nat.add_sub_cancel]
  have h_pos : 0 < ℓ := lt_trans zero_lt_one h_l
  exact ℓ.pow_log_le_self (by positivity)

/--
[ecmSmoothExponent_bound_lt](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECM.lean)
-/
@[path]
private lemma ecmSmoothExponent_bound_lt_path
  {ℓ M : ℕ}
-- given
  (h_l : ℓ > 1) :
-- imply
  (Nat.sqrt M + 1)² < ℓ ^ ecmSmoothExponent ℓ M := by
-- proof
  simp only [ecmSmoothExponent]
  exact Nat.lt_pow_succ_log_self h_l _

/--
[ecmSmoothScalar_pos](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECM.lean)
-/
@[path]
private lemma ecmSmoothScalar_pos_path
  {B M : ℕ} :
-- imply
  0 < ecmSmoothScalar B M := by
-- proof
  apply Finset.prod_pos
  intro ℓ h_l
  exact Nat.pos_of_ne_zero (pow_ne_zero _ (Finset.mem_filter.mp h_l).2.ne_zero)

/--
[ecmPartialScalar_pos](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECM.lean)
-/
@[path]
private lemma ecmPartialScalar_pos_path
  {ℓ₁ M : ℕ} :
-- imply
  0 < ecmPartialScalar ℓ₁ M := by
-- proof
  apply Finset.prod_pos
  intro ℓ h_l
  exact Nat.pos_of_ne_zero (pow_ne_zero _ (Finset.mem_filter.mp h_l).2.ne_zero)

/--
[ecmSmoothScalar_smooth](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECM.lean)
-/
@[path]
private lemma ecmSmoothScalar_smooth_path
  {B M : ℕ} :
-- imply
  ecmSmoothScalar B M ∈ Nat.smoothNumbers B := by
-- proof
  rw [Nat.mem_smoothNumbers]
  constructor
  · exact (ecmSmoothScalar_pos_path (B := B) (M := M)).ne'
  ·
    intro q h_q
    rw [Nat.mem_primeFactorsList (ecmSmoothScalar_pos_path (B := B) (M := M)).ne'] at h_q
    obtain ⟨h_qp, h_q_dvd⟩ := h_q
    simp only [ecmSmoothScalar] at h_q_dvd
    rw [h_qp.prime.dvd_finsetProd_iff (fun ℓ => ℓ ^ ecmSmoothExponent ℓ M)] at h_q_dvd
    obtain ⟨ℓ, h_l_mem, h_q_dvd_pow⟩ := h_q_dvd
    rw [Finset.mem_filter, Finset.mem_range] at h_l_mem
    have h_q_dvd_ℓ := h_qp.dvd_of_dvd_pow h_q_dvd_pow
    have h_qℓ := (Nat.prime_dvd_prime_iff_eq h_qp h_l_mem.2).mp h_q_dvd_ℓ
    omega

/--
[ecmPartialScalar_smooth](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECM.lean)
-/
@[path]
private lemma ecmPartialScalar_smooth_path
  {ℓ₁ M : ℕ} :
-- imply
  ecmPartialScalar ℓ₁ M ∈ Nat.smoothNumbers (ℓ₁ + 1) := by
-- proof
  rw [Nat.mem_smoothNumbers]
  constructor
  · exact (ecmPartialScalar_pos_path (ℓ₁ := ℓ₁) (M := M)).ne'
  ·
    intro q h_q
    rw [Nat.mem_primeFactorsList (ecmPartialScalar_pos_path (ℓ₁ := ℓ₁) (M := M)).ne'] at h_q
    obtain ⟨h_qp, h_q_dvd⟩ := h_q
    simp only [ecmPartialScalar] at h_q_dvd
    rw [h_qp.prime.dvd_finsetProd_iff (fun ℓ => ℓ ^ ecmSmoothExponent ℓ M)] at h_q_dvd
    obtain ⟨ℓ, h_l_mem, h_q_dvd_pow⟩ := h_q_dvd
    rw [Finset.mem_filter, Finset.mem_range] at h_l_mem
    have h_q_dvd_ℓ := h_qp.dvd_of_dvd_pow h_q_dvd_pow
    have h_qℓ := (Nat.prime_dvd_prime_iff_eq h_qp h_l_mem.2).mp h_q_dvd_ℓ
    omega

/--
[Nat.factorization_le_log_of_pos'](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECM.lean)
-/
@[path]
private lemma factorization_le_log_of_pos_path
  [NeZero (n : ℕ)]
  {p : ℕ}
-- given
  (h_p : p > 1) :
-- imply
  n.factorization p ≤ Nat.log p n :=
-- proof
  Nat.le_log_of_pow_le h_p (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne n)) (Nat.ordProj_dvd n p))

/--
[prime_pow_dvd_ecmSmoothScalar](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECM.lean)
-/
@[path]
private lemma prime_pow_dvd_ecmSmoothScalar_path
  {B M p : ℕ}
-- given
  (h_p : Nat.Prime p)
  (h_pB : p < B) :
-- imply
  p ^ ecmSmoothExponent p M ∣ ecmSmoothScalar B M :=
-- proof
  Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h_pB, h_p⟩)

/--
[prime_pow_dvd_ecmPartialScalar](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECM.lean)
-/
@[path]
private lemma prime_pow_dvd_ecmPartialScalar_path
  {ℓ₁ M p : ℕ}
-- given
  (h_p : Nat.Prime p)
  (h_pℓ : p ≤ ℓ₁) :
-- imply
  p ^ ecmSmoothExponent p M ∣ ecmPartialScalar ℓ₁ M :=
-- proof
  Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h_pℓ), h_p⟩)

/--
[smooth_dvd_ecmSmoothScalar](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECM.lean)
-/
@[path]
private lemma smooth_dvd_ecmSmoothScalar_path
  {n B M : ℕ}
-- given
  (h_n : n ≠ 0)
  (h_smooth : n ∈ Nat.smoothNumbers B)
  (h_bound : n ≤ (Nat.sqrt M + 1)²) :
-- imply
  n ∣ ecmSmoothScalar B M := by
-- proof
  rw [Nat.mem_smoothNumbers] at h_smooth
  rw [← Nat.factorization_le_iff_dvd h_n (ecmSmoothScalar_pos_path (B := B) (M := M)).ne']
  intro p
  if h_p : Nat.Prime p then
    if hfp : n.factorization p = 0 then
      simp [hfp]
    else
      have h_pn : p ∈ n.primeFactorsList := by
        rw [Nat.mem_primeFactorsList h_n]
        exact ⟨h_p, (h_p.dvd_iff_one_le_factorization h_n).mpr (Nat.pos_of_ne_zero hfp)⟩
      have h_pB : p < B := h_smooth.2 p h_pn
      have hdvd := prime_pow_dvd_ecmSmoothScalar_path (M := M) h_p h_pB
      have h_fact := (h_p.pow_dvd_iff_le_factorization (ecmSmoothScalar_pos_path (B := B) (M := M)).ne').mp hdvd
      calc
        _ ≤ Nat.log p n := @factorization_le_log_of_pos_path n ⟨h_n⟩ p h_p.one_lt
        _ ≤ Nat.log p ((Nat.sqrt M + 1)²) := Nat.log_mono_right h_bound
        _ ≤ (ecmSmoothScalar B M).factorization p := by
          simp only [ecmSmoothExponent] at h_fact; omega
  else
    simp [h_p]

/--
[smooth_dvd_ecmPartialScalar](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECM.lean)
-/
@[path]
private lemma smooth_dvd_ecmPartialScalar_path
  {n ℓ₁ M : ℕ}
-- given
  (h_n : n ≠ 0)
  (h_smooth : n ∈ Nat.smoothNumbers (ℓ₁ + 1))
  (h_bound : n ≤ (Nat.sqrt M + 1)²) :
-- imply
  n ∣ ecmPartialScalar ℓ₁ M := by
-- proof
  rw [Nat.mem_smoothNumbers] at h_smooth
  rw [← Nat.factorization_le_iff_dvd h_n (ecmPartialScalar_pos_path (ℓ₁ := ℓ₁) (M := M)).ne']
  intro p
  if h_p : Nat.Prime p then
    if hfp : n.factorization p = 0 then
      simp [hfp]
    else
      have h_pn : p ∈ n.primeFactorsList := by
        rw [Nat.mem_primeFactorsList h_n]
        exact ⟨h_p, (h_p.dvd_iff_one_le_factorization h_n).mpr (Nat.pos_of_ne_zero hfp)⟩
      have h_pB : p < ℓ₁ + 1 := h_smooth.2 p h_pn
      have h_pℓ : p ≤ ℓ₁ := by omega
      have hdvd := prime_pow_dvd_ecmPartialScalar_path (ℓ₁ := ℓ₁) (M := M) h_p h_pℓ
      have h_fact := (h_p.pow_dvd_iff_le_factorization (ecmPartialScalar_pos_path (ℓ₁ := ℓ₁) (M := M)).ne').mp hdvd
      calc
        _ ≤ Nat.log p n := @factorization_le_log_of_pos_path n ⟨h_n⟩ p h_p.one_lt
        _ ≤ Nat.log p ((Nat.sqrt M + 1)²) := Nat.log_mono_right h_bound
        _ ≤ (ecmPartialScalar ℓ₁ M).factorization p := by
          simp only [ecmSmoothExponent] at h_fact; omega
  else
    simp [h_p]

/--
[ecm_correctness](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECM.lean)
-/
@[path]
private lemma ecm_correctness_path
  {p₁ p₂ ℓ₁ : ℕ} [Fact (Nat.Prime p₁)] [Fact (Nat.Prime p₂)]
  {c_cfg : ECMConfig}
  {p_params : ECMCurveParams}
  {P₁ : (p_params.curveModP p₁).Point}
  {P₂ : (p_params.curveModP p₂).Point}
-- given
  (h_p₁M : p₁ ≤ c_cfg.M)
  (h_smooth₁ : addOrderOf P₁ ∈ Nat.smoothNumbers (ℓ₁ + 1))
  (h_ord1_bound : addOrderOf P₁ ≤ (Nat.sqrt p₁ + 1)²)
  (h_notsmooth₂ : addOrderOf P₂ ∉ Nat.smoothNumbers (ℓ₁ + 1)) :
-- imply
  ecmPartialScalar ℓ₁ c_cfg.M • P₁ = 0 ∧ ecmPartialScalar ℓ₁ c_cfg.M • P₂ ≠ 0 := by
-- proof
  constructor
  ·
    apply addOrderOf_dvd_iff_nsmul_eq_zero.mp
    apply smooth_dvd_ecmPartialScalar_path (Nat.mem_smoothNumbers.mp h_smooth₁).1 h_smooth₁
    calc
      _ ≤ (Nat.sqrt p₁ + 1)² := h_ord1_bound
      _ ≤ (Nat.sqrt c_cfg.M + 1)² := by
        apply Nat.pow_le_pow_left
        exact Nat.add_le_add_right (Nat.sqrt_le_sqrt h_p₁M) 1
  ·
    intro h
    apply h_notsmooth₂
    exact Nat.mem_smoothNumbers_of_dvd (ecmPartialScalar_smooth_path (ℓ₁ := ℓ₁) (M := c_cfg.M))
      (addOrderOf_dvd_of_nsmul_eq_zero h)

/--
[shortWeierstrass_Δ](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECM.lean)

`-16 (4 a³ + 27 b²)`.
-/
public abbrev shortWeierstrass_Δ
  {R : Type*} [CommRing R]
-- given
  (a b : R) :
-- imply
  (shortWeierstrass a b).Δ = -16 * ecmDiscriminant a b :=
-- proof
  _root_.main (a := a) (b := b)

/--
[ECMCurveParams.point_on_curve](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECM.lean)
-/
public abbrev ECMCurveParams.point_on_curve
  {params : ECMCurveParams} :
-- imply
  WeierstrassCurve.Affine.Equation params.curve params.x₀ params.y₀ :=
-- proof
  _root_.point_on_curve_path (p_params := params)

/--
[ecmSmoothExponent_bound_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECM.lean)
-/
public abbrev ecmSmoothExponent_bound_le
  {ℓ M : ℕ}
-- given
  (hℓ : 1 < ℓ) :
-- imply
  ℓ ^ (ecmSmoothExponent ℓ M - 1) ≤ (Nat.sqrt M + 1)² :=
-- proof
  _root_.ecmSmoothExponent_bound_le_path hℓ

/--
[ecmSmoothExponent_bound_lt](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECM.lean)
-/
public abbrev ecmSmoothExponent_bound_lt
  {ℓ M : ℕ}
-- given
  (hℓ : 1 < ℓ) :
-- imply
  (Nat.sqrt M + 1)² < ℓ ^ ecmSmoothExponent ℓ M :=
-- proof
  _root_.ecmSmoothExponent_bound_lt_path hℓ

/--
[ecmSmoothScalar_pos](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECM.lean)
-/
public abbrev ecmSmoothScalar_pos
  {B M : ℕ} :
-- imply
  0 < ecmSmoothScalar B M :=
-- proof
  _root_.ecmSmoothScalar_pos_path (B := B) (M := M)

/--
[ecmPartialScalar_pos](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECM.lean)
-/
public abbrev ecmPartialScalar_pos
  {ℓ₁ M : ℕ} :
-- imply
  0 < ecmPartialScalar ℓ₁ M :=
-- proof
  _root_.ecmPartialScalar_pos_path (ℓ₁ := ℓ₁) (M := M)

/--
[ecmSmoothScalar_smooth](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECM.lean)
-/
public abbrev ecmSmoothScalar_smooth
  {B M : ℕ} :
-- imply
  ecmSmoothScalar B M ∈ Nat.smoothNumbers B :=
-- proof
  _root_.ecmSmoothScalar_smooth_path (B := B) (M := M)

/--
[ecmPartialScalar_smooth](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECM.lean)
-/
public abbrev ecmPartialScalar_smooth
  {ℓ₁ M : ℕ} :
-- imply
  ecmPartialScalar ℓ₁ M ∈ Nat.smoothNumbers (ℓ₁ + 1) :=
-- proof
  _root_.ecmPartialScalar_smooth_path (ℓ₁ := ℓ₁) (M := M)

/--
[Nat.factorization_le_log_of_pos'](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECM.lean)
-/
public abbrev Nat.factorization_le_log_of_pos'
  {n p : ℕ}
-- given
  (hn : 0 < n)
  (hp : 1 < p) :
-- imply
  n.factorization p ≤ Nat.log p n :=
-- proof
  @_root_.factorization_le_log_of_pos_path n ⟨Nat.ne_of_gt hn⟩ p hp

/--
[prime_pow_dvd_ecmSmoothScalar](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECM.lean)
-/
public abbrev prime_pow_dvd_ecmSmoothScalar
  {B M p : ℕ}
-- given
  (hp : Nat.Prime p)
  (hpB : p < B) :
-- imply
  p ^ ecmSmoothExponent p M ∣ ecmSmoothScalar B M :=
-- proof
  _root_.prime_pow_dvd_ecmSmoothScalar_path (B := B) (M := M) (p := p) hp hpB

/--
[prime_pow_dvd_ecmPartialScalar](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECM.lean)
-/
public abbrev prime_pow_dvd_ecmPartialScalar
  {ℓ₁ M p : ℕ}
-- given
  (hp : Nat.Prime p)
  (hpB : p ≤ ℓ₁) :
-- imply
  p ^ ecmSmoothExponent p M ∣ ecmPartialScalar ℓ₁ M :=
-- proof
  _root_.prime_pow_dvd_ecmPartialScalar_path (ℓ₁ := ℓ₁) (M := M) (p := p) hp hpB

/--
[smooth_dvd_ecmSmoothScalar](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECM.lean)
-/
public abbrev smooth_dvd_ecmSmoothScalar
  {n B M : ℕ}
-- given
  (hn : n ≠ 0)
  (hsmooth : n ∈ Nat.smoothNumbers B)
  (hbound : n ≤ (Nat.sqrt M + 1)²) :
-- imply
  n ∣ ecmSmoothScalar B M :=
-- proof
  _root_.smooth_dvd_ecmSmoothScalar_path (n := n) (B := B) (M := M) hn hsmooth hbound

/--
[smooth_dvd_ecmPartialScalar](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECM.lean)
-/
public abbrev smooth_dvd_ecmPartialScalar
  {n ℓ₁ M : ℕ}
-- given
  (hn : n ≠ 0)
  (hsmooth : n ∈ Nat.smoothNumbers (ℓ₁ + 1))
  (hbound : n ≤ (Nat.sqrt M + 1)²) :
-- imply
  n ∣ ecmPartialScalar ℓ₁ M :=
-- proof
  _root_.smooth_dvd_ecmPartialScalar_path (n := n) (ℓ₁ := ℓ₁) (M := M) hn hsmooth hbound

/--
[ecm_correctness](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/ECM.lean)
-/
public abbrev ecm_correctness
  {cfg : ECMConfig}
  {params : ECMCurveParams}
  {p₁ p₂ : ℕ}
  [Fact (Nat.Prime p₁)]
  [Fact (Nat.Prime p₂)]
  {ℓ₁ : ℕ}
  {P₁ : (params.curveModP p₁).Point}
  {P₂ : (params.curveModP p₂).Point}
-- given
  (_ : p₁ ≠ p₂)
  (_ : p₁ ∣ cfg.N)
  (_ : p₂ ∣ cfg.N)
  (hp₁M : p₁ ≤ cfg.M)
  (_ : ¬ (↑cfg.N : ℤ) ∣ params.disc)
  (_ : Nat.Prime ℓ₁)
  (_ : ℓ₁ < cfg.B)
  (hsmooth₁ : addOrderOf P₁ ∈ Nat.smoothNumbers (ℓ₁ + 1))
  (hord₁_bound : addOrderOf P₁ ≤ (Nat.sqrt p₁ + 1)²)
  (hnotsmooth₂ : addOrderOf P₂ ∉ Nat.smoothNumbers (ℓ₁ + 1)) :
-- imply
  ecmPartialScalar ℓ₁ cfg.M • P₁ = 0 ∧ ecmPartialScalar ℓ₁ cfg.M • P₂ ≠ 0 :=
-- proof
  _root_.ecm_correctness_path (c_cfg := cfg) (p_params := params)
    (p₁ := p₁) (p₂ := p₂) (ℓ₁ := ℓ₁) (P₁ := P₁) (P₂ := P₂)
    (h_p₁M := hp₁M) (h_smooth₁ := hsmooth₁)
    (h_ord1_bound := hord₁_bound) (h_notsmooth₂ := hnotsmooth₂)


-- created on 2026-10-23
-- updated on 2026-12-23
