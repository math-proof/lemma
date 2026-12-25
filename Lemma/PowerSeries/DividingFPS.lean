module
public import Initialize.Tactic.Attr.Basic
public import Def.RingTheory.PowerSeries.DividingFPS.Part2
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open scoped BigOperators
open AlgebraicCombinatorics


/-- **Theorem (thm.commring.inverse-uni)**: In a commutative ring, inverses are unique.
If `a * b = 1` and `a * c = 1`, then `b = c`.
This follows from Mathlib's `left_inv_eq_right_inv`. -/
@[path]
private lemma main
  [CommRing L]
  {a b c : L}
-- given
  (h_b : a * b = 1)
  (h_c : a * c = 1) :
-- imply
  b = c :=
-- proof
  left_inv_eq_right_inv ((mul_comm a b).symm.trans h_b) h_c

/-- Variant of `inverse_unique`: if `a` is a unit, any element `b` with `a * b = 1`
equals the canonical inverse `ha.unit⁻¹`. -/
@[path]
private lemma inverse_unique_of_isUnit
  [CommRing L]
  {a b : L}
-- given
  (h_a : IsUnit a)
  (h_b : a * b = 1) :
-- imply
  b = h_a.unit⁻¹ := by
-- proof
  have : a * ↑h_a.unit⁻¹ = 1 := h_a.mul_val_inv
  exact main h_b this

/-- **Proposition (prop.commring.fracs.1a)**: For an invertible element `a`,
    the inverse `a⁻¹` equals `1/a` (i.e., `1 * a⁻¹`).
    This is essentially definitional in Mathlib. -/
@[path]
private lemma fracs1_inv_eq_one_mul_inv
  [CommRing L]
-- given
  (u : Lˣ) :
-- imply
  (u⁻¹ : Lˣ) = 1 * u⁻¹ := by
-- proof
  simp

/-- **Proposition (prop.commring.fracs.1b)**: If `a` and `b` are invertible,
    then `a * b` is invertible. -/
@[path]
private lemma fracs1_isUnit_mul
  [CommRing L]
  {a b : L}
-- given
  (h_a : IsUnit a)
  (h_b : IsUnit b) :
-- imply
  IsUnit (a * b) :=
-- proof
  h_a.mul h_b

/-- **Proposition (prop.commring.fracs.1b)**: `(a * b)⁻¹ = b⁻¹ * a⁻¹` for units. -/
@[path]
private lemma fracs1_mul_inv_rev
  [CommRing L]
-- given
  (u v : Lˣ) :
-- imply
  (u * v)⁻¹ = v⁻¹ * u⁻¹ :=
-- proof
  mul_inv_rev u v

/-- **Proposition (prop.commring.fracs.1b)**: In a commutative ring,
    `(a * b)⁻¹ = a⁻¹ * b⁻¹` for units. -/
@[path]
private lemma fracs1_mul_inv_comm
  [CommRing L]
-- given
  (u v : Lˣ) :
-- imply
  (u * v)⁻¹ = u⁻¹ * v⁻¹ := by
-- proof
  rw [mul_inv_rev, mul_comm]

/-- **Proposition (prop.commring.fracs.1c)**: For a unit `u` and integer `n`,
    `u^{-n} = (u⁻¹)^n`. -/
@[path]
private lemma fracs1_zpow_neg_eq_inv_zpow
  [CommRing L]
-- given
  (u : Lˣ)
  (n : ℤ) :
-- imply
  u ^ (-n : ℤ) = u⁻¹ ^ n := by
-- proof
  rw [zpow_neg, inv_zpow]

/-- **Proposition (prop.commring.fracs.1c)**: For a unit `u` and integer `n`,
    `u^{-n} = (u^n)⁻¹`. -/
@[path]
private lemma fracs1_zpow_neg_eq_zpow_inv
  [CommRing L]
-- given
  (u : Lˣ)
  (n : ℤ) :
-- imply
  u ^ (-n : ℤ) = (u ^ n)⁻¹ :=
-- proof
  zpow_neg u n

/-- **Proposition (prop.commring.fracs.1d)**: `a^{n+m} = a^n * a^m` for all integers `n, m`. -/
@[path]
private lemma fracs1_zpow_add
  [CommRing L]
-- given
  (u : Lˣ)
  (n m : ℤ) :
-- imply
  u ^ (n + m) = u ^ n * u ^ m :=
-- proof
  zpow_add u n m

/-- **Proposition (prop.commring.fracs.1d)**: `(a * b)^n = a^n * b^n` for all integers `n`. -/
@[path]
private lemma fracs1_mul_zpow
  [CommRing L]
-- given
  (u v : Lˣ)
  (n : ℤ) :
-- imply
  (u * v) ^ n = u ^ n * v ^ n :=
-- proof
  mul_zpow u v n

/-- **Proposition (prop.commring.fracs.1d)**: `(a^n)^m = a^{nm}` for all integers `n, m`. -/
@[path]
private lemma fracs1_zpow_mul
  [CommRing L]
-- given
  (u : Lˣ)
  (n m : ℤ) :
-- imply
  (u ^ n) ^ m = u ^ (n * m) :=
-- proof
  (zpow_mul u n m).symm

/-- **Proposition (prop.commring.fracs.1e)**: `b/a + d/c = (bc + ad)/(ac)`. -/
@[path]
private lemma fracs1_div_add_div
  [CommRing L]
-- given
  (a c : Lˣ)
  (b d : L) :
-- imply
  divByUnit b a + divByUnit d c = divByUnit (b * (c : L) + (a : L) * d) (a * c) := by
-- proof
  unfold divByUnit
  simp only [Units.val_mul, mul_inv_rev]
  have h_a : (↑a⁻¹ : L) * (↑a : L) = 1 := by simp
  have h_c : (↑c⁻¹ : L) * (↑c : L) = 1 := by simp
  have hcomm : (↑a⁻¹ : L) * (↑c⁻¹ : L) = (↑c⁻¹ : L) * (↑a⁻¹ : L) := by ring
  calc
    _ = b * ↑a⁻¹ * (↑c⁻¹ * ↑c) + ↑a⁻¹ * ↑a * d * ↑c⁻¹ := by rw [h_a, h_c]; ring
    _ = b * (↑a⁻¹ * ↑c⁻¹) * ↑c + ↑a * d * (↑a⁻¹ * ↑c⁻¹) := by ring
    _ = (b * ↑c + ↑a * d) * (↑a⁻¹ * ↑c⁻¹) := by ring
    _ = (b * ↑c + ↑a * d) * (↑c⁻¹ * ↑a⁻¹) := by rw [hcomm]

/-- **Proposition (prop.commring.fracs.1e)**: `(b/a) * (d/c) = (bd)/(ac)`. -/
@[path]
private lemma fracs1_div_mul_div
  [CommRing L]
-- given
  (a c : Lˣ)
  (b d : L) :
-- imply
  divByUnit b a * divByUnit d c = divByUnit (b * d) (a * c) := by
-- proof
  unfold divByUnit
  simp only [Units.val_mul, mul_inv_rev]
  ring

/-- **Proposition (prop.commring.fracs.1f)**: `c/a = b` iff `c = a * b`. -/
@[path]
private lemma fracs1_div_eq_iff
  [CommRing L]
-- given
  (a : Lˣ)
  (b c : L) :
-- imply
  divByUnit c a = b ↔ c = (a : L) * b := by
-- proof
  unfold divByUnit
  constructor
  ·
    intro h
    calc
      _ = c * (↑a⁻¹ * ↑a) := by simp
      _ = c * ↑a⁻¹ * ↑a := by ring
      _ = b * ↑a := by rw [h]
      _ = ↑a * b := by ring
  ·
    intro h
    rw [h]
    have : (↑a : L) * (↑a⁻¹ : L) = 1 := by simp
    calc
      _ = b * (↑a * ↑a⁻¹) := by ring
      _ = b * 1 := by rw [this]
      _ = b := by ring

/-- An FPS is invertible iff its constant term is invertible.
  Label: prop.fps.invertible -/
@[path]
private lemma fps_invertible_iff_constantCoeff
  [CommRing K]
-- given
  (a : PowerSeries K) :
-- imply
  IsUnit a ↔ IsUnit a.constantCoeff :=
-- proof
  PowerSeries.isUnit_iff_constantCoeff

/-- **Corollary (cor.fps.invertible.field)**: Over a field, an FPS is invertible
iff its constant term is nonzero.
Label: cor.fps.invertible.field -/
@[path]
private lemma fps_invertible_iff_constantCoeff_ne_zero
  [Field F]
-- given
  (a : PowerSeries F) :
-- imply
  IsUnit a ↔ a.constantCoeff ≠ 0 :=
-- proof
  (fps_invertible_iff_constantCoeff a).trans isUnit_iff_ne_zero

/-- The constant term of the inverse of an FPS equals the inverse of its constant term.
This is a direct corollary of Mathlib's `PowerSeries.constantCoeff_inv`.
Label: fps_inv_coeff_zero -/
@[path]
private lemma fps_inv_coeff_zero
  [Field F]
-- given
  (f : PowerSeries F) :
-- imply
  PowerSeries.coeff 0 f⁻¹ = (PowerSeries.coeff 0 f)⁻¹ := by
-- proof
  simp only [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_inv]

/-- Recurrence for coefficients of the inverse of an FPS.
For n > 0: `[x^n]f⁻¹ = -(f₀)⁻¹ · ∑_{k=1}^n f_k · [x^{n-k}]f⁻¹`

This is a reformulation of Mathlib's `PowerSeries.coeff_inv` that expresses the
recurrence in terms of a sum over `Finset.range (n + 1)` with shifted indices,
which matches the standard textbook formula.

The recurrence shows that each coefficient of `f⁻¹` can be computed from:
- The constant term `f₀` (which must be nonzero for `f` to be invertible)
- The coefficients `f₁, f₂, ..., f_n` of `f`
- The previously computed coefficients `[x^0]f⁻¹, [x^1]f⁻¹, ..., [x^{n-1}]f⁻¹`

Label: fps_inv_coeff_succ -/
@[path]
private lemma fps_inv_coeff_succ
  [Field F]
-- given
  (f : PowerSeries F)
  (n : ℕ) :
-- imply
  PowerSeries.coeff (n + 1) f⁻¹ = -(PowerSeries.coeff 0 f)⁻¹ * ∑ k < n + 1, PowerSeries.coeff (k + 1) f * PowerSeries.coeff (n - k) f⁻¹ := by
-- proof
  -- Use Mathlib's coeff_inv
  rw [PowerSeries.coeff_inv]
  simp only [Nat.succ_ne_zero, ↓reduceIte, PowerSeries.coeff_zero_eq_constantCoeff]
  -- Need to show the sums are equal
  congr 1
  -- Use the antidiagonal to range conversion
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    if j < n + 1 then PowerSeries.coeff i f * PowerSeries.coeff j f⁻¹ else 0) (n + 1)]
  -- Split off k=0 term (which is 0) and reindex the rest
  have h0 : (0 : ℕ) ∈ Finset.range (n + 2) := Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_erase_add _ _ h0]
  simp only [Nat.sub_zero]
  -- The k=0 term: if n+1 < n+1 then ... else 0 = 0
  have h0_eq : (if n + 1 < n + 1 then PowerSeries.coeff 0 f * PowerSeries.coeff (n + 1) f⁻¹
      else 0) = 0 := by simp
  rw [h0_eq, add_zero]
  have herase : (Finset.range (n + 2)).erase 0 = Finset.Icc 1 (n + 1) := by
    ext x
    simp only [Finset.mem_erase, ne_eq, Finset.mem_range, Finset.mem_Icc]
    omega
  rw [herase]
  -- Icc 1 (n+1) = image (· + 1) (range (n+1))
  have hIcc : Finset.Icc 1 (n + 1) = Finset.image (· + 1) (Finset.range (n + 1)) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    ·
      intro ⟨h1, h2⟩
      use x - 1
      omega
    ·
      intro ⟨y, hy, hxy⟩
      omega
  rw [hIcc, Finset.sum_image]
  ·
    rw [Nat.Iio_eq_range]
    apply Finset.sum_congr rfl
    intro k hk
    simp only [Finset.mem_range] at hk
    have hcond : n + 1 - (k + 1) < n + 1 := by omega
    simp only [hcond, ↓reduceIte]
    have hsub : n + 1 - (k + 1) = n - k := by omega
    rw [hsub]
  ·
    intro x _ y _ hxy
    exact Nat.succ_injective hxy

/-- Helper lemma: For an invertible FPS `f`, the unit inverse `hf.unit⁻¹` equals `f⁻¹`.
This connects the `IsUnit` formulation with the direct inverse. -/
@[path]
private lemma fps_isUnit_inv_eq_inv
  [Field F]
  {f : PowerSeries F}
-- given
  (h_f : IsUnit f) :
-- imply
  (↑h_f.unit⁻¹ : PowerSeries F) = f⁻¹ := by
-- proof
  have hne : f.constantCoeff ≠ 0 :=
    isUnit_iff_ne_zero.mp (PowerSeries.isUnit_iff_constantCoeff.mp h_f)
  have hmul : f * ↑h_f.unit⁻¹ = 1 := h_f.mul_val_inv
  symm
  rwa [PowerSeries.inv_eq_iff_mul_eq_one hne, mul_comm]

/-- The constant term of the inverse of an invertible FPS equals the inverse of its constant term.
This is the `IsUnit` version of `fps_inv_coeff_zero`.
Label: fps_inv_coeff_zero_isUnit -/
@[path]
private lemma fps_inv_coeff_zero_isUnit
  [Field F]
  {f : PowerSeries F}
-- given
  (h_f : IsUnit f) :
-- imply
  PowerSeries.coeff 0 (↑h_f.unit⁻¹ : PowerSeries F) = (PowerSeries.coeff 0 f)⁻¹ := by
-- proof
  rw [fps_isUnit_inv_eq_inv (f := f) h_f, fps_inv_coeff_zero]

/-- Recurrence for coefficients of the inverse of an invertible FPS.
This is the `IsUnit` version of `fps_inv_coeff_succ`.
Label: fps_inv_coeff_succ_isUnit -/
@[path]
private lemma fps_inv_coeff_succ_isUnit
  [Field F]
  {f : PowerSeries F}
-- given
  (h_f : IsUnit f)
  (n : ℕ) :
-- imply
  PowerSeries.coeff (n + 1) (↑h_f.unit⁻¹ : PowerSeries F) = -(PowerSeries.coeff 0 f)⁻¹ * ∑ k < n + 1, PowerSeries.coeff (k + 1) f * PowerSeries.coeff (n - k) (↑h_f.unit⁻¹ : PowerSeries F) := by
-- proof
  simp only [fps_isUnit_inv_eq_inv (f := f) h_f, fps_inv_coeff_succ]

/-- **Proposition (prop.fps.invertible.1+x)**: The FPS `1+x` is invertible, with inverse
`1 - x + x^2 - x^3 + ...`.
Label: prop.fps.invertible.1+x -/
@[path]
private lemma fps_onePlusX_isUnit
  [CommRing K] :
-- imply
  IsUnit (1 + PowerSeries.X : PowerSeries K) := by
-- proof
  rw [fps_invertible_iff_constantCoeff]
  simp [PowerSeries.constantCoeff_X]

/-- The inverse of `1+x` is `Σ_{n ∈ ℕ} (-1)^n x^n`.
Note: This requires `K` to be a field to have `Inv` instance on `PowerSeries K`.
Label: prop.fps.invertible.1+x -/
@[path]
private lemma fps_onePlusX_inv
  [Field F] :
-- imply
  (1 + PowerSeries.X : PowerSeries F)⁻¹ = PowerSeries.mk fun n => (-1 : F) ^ n := by
-- proof
  -- (1 - X)⁻¹ = mk 1 (the power series with all coefficients 1)
  have h1 : (1 - PowerSeries.X : PowerSeries F)⁻¹ = PowerSeries.mk 1 := by
    have h_c : (1 - PowerSeries.X : PowerSeries F).constantCoeff ≠ 0 := by simp
    symm
    rw [PowerSeries.eq_inv_iff_mul_eq_one h_c]
    exact PowerSeries.mk_one_mul_one_sub_eq_one F
  -- rescale (-1) maps (1 - X) to (1 + X)
  have h2 : (1 - PowerSeries.X : PowerSeries F).rescale (-1 : F) = 1 + PowerSeries.X := by
    ext n
    simp only [PowerSeries.coeff_rescale, map_sub, map_one, PowerSeries.coeff_one]
    cases n with
    | zero => simp
    | succ n =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, PowerSeries.coeff_X]
      split_ifs with h
      · simp [h]
      ·
        have hn : n ≠ 0 := by omega
        simp [PowerSeries.coeff_X, hn]
  -- rescale preserves inverses (as a ring homomorphism)
  have h3 : PowerSeries.rescale (-1 : F) ((1 - PowerSeries.X : PowerSeries F)⁻¹) =
      (PowerSeries.rescale (-1 : F) (1 - PowerSeries.X))⁻¹ := by
    have h_c : (1 - PowerSeries.X : PowerSeries F).constantCoeff ≠ 0 := by simp
    have h_c' : PowerSeries.constantCoeff (PowerSeries.rescale (-1 : F) (1 - PowerSeries.X)) ≠ 0 := by
      rw [h2]; simp
    symm
    rw [PowerSeries.inv_eq_iff_mul_eq_one h_c', ← (PowerSeries.rescale (-1 : F)).map_mul,
        PowerSeries.inv_mul_cancel _ h_c]
    simp
  -- Combine: (1+X)⁻¹ = rescale(-1)((1-X)⁻¹) = rescale(-1)(mk 1) = mk ((-1)^n)
  rw [← h2, ← h3, h1]
  ext n
  simp only [PowerSeries.coeff_rescale, PowerSeries.coeff_mk, Pi.one_apply, mul_one]

/-- **Theorem (thm.binom.upneg-n)**: Upper negation formula for binomial coefficients.
For `r` in a BinomialRing `R` and `k ∈ ℕ`, we have `C(-r, k) = (-1)^k * C(r+k-1, k)`.

Note: In Mathlib, generalized binomial coefficients are defined via `Ring.choose`
for `BinomialRing`s. This generalizes the classical formula for `n ∈ ℂ`.
Label: thm.binom.upneg-n -/
@[path]
private lemma binomUpperNegation
  [CommRing R]
  [BinomialRing R]
  [NatPowAssoc R]
-- given
  (r : R)
  (k : ℕ) :
-- imply
  Ring.choose (-r) k = (-1 : R) ^ k * Ring.choose (r + k - 1) k := by
-- proof
  rw [Ring.choose_neg]
  simp only [Int.negOnePow_def, zpow_natCast, Units.smul_def, Units.val_pow_eq_pow_val,
    Units.val_neg, Units.val_one]
  ring

/-- Specialization of `binomUpperNegation` to integers.
For `n ∈ ℤ` and `k ∈ ℕ`, we have `C(-n, k) = (-1)^k * C(k+n-1, k)`.
Label: thm.binom.upneg-n -/
@[path]
private lemma binomUpperNegation_int
-- given
  (n : ℤ)
  (k : ℕ) :
-- imply
  Ring.choose (-n) k = (-1 : ℤ) ^ k * Ring.choose (k + n - 1) k := by
-- proof
  have := binomUpperNegation (R := ℤ) n k
  convert this using 2
  ring_nf

/-- **Proposition (prop.fps.anti-newton-binom)**: For each `n ∈ ℕ`, we have
`(1+x)^{-n} = Σ_{k ∈ ℕ} (-1)^k * C(n+k-1, k) * x^k`.

Note: We express this using the inverse since PowerSeries over a general ring
doesn't have integer power operations.
Label: prop.fps.anti-newton-binom -/
@[path]
private lemma fps_onePlusX_pow_neg
  [Field F]
  [BinomialRing F]
-- given
  (n : ℕ) :
-- imply
  (1 + PowerSeries.X : PowerSeries F)⁻¹ ^ n = PowerSeries.mk fun k => (-1 : F) ^ k * Ring.choose ((n : ℤ) + k - 1) k := by
-- proof
  -- Step 1: Show (1+X)^{-1} = binomialSeries F (-1)
  have h_base : (1 + PowerSeries.X : PowerSeries F)⁻¹ = PowerSeries.binomialSeries F (-1 : ℤ) := by
    -- Use rescale relationship: rescale (-1) transforms (1-X) to (1+X)
    have h1 : (1 - PowerSeries.X : PowerSeries F).rescale (-1 : F) = 1 + PowerSeries.X := by
      ext n
      simp only [PowerSeries.coeff_rescale, map_sub, map_one, PowerSeries.coeff_one]
      cases n with
      | zero => simp
      | succ n =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, PowerSeries.coeff_X]
        split_ifs with h
        · simp [h]
        ·
          have : n ≠ 0 := by omega
          simp [PowerSeries.coeff_X, this]
    have h2 : PowerSeries.rescale (-1 : F) (PowerSeries.invOneSubPow F 1).val =
        PowerSeries.binomialSeries F (-1 : ℤ) := PowerSeries.rescale_neg_one_invOneSubPow 1
    have h3 : (PowerSeries.invOneSubPow F 1).val = (1 - PowerSeries.X : PowerSeries F)⁻¹ := by
      rw [PowerSeries.invOneSubPow_eq_inv_one_sub_pow]
      simp only [pow_one]
      have hunit : IsUnit (1 - PowerSeries.X : PowerSeries F) := by
        rw [PowerSeries.isUnit_iff_constantCoeff]
        simp
      have h_c : (1 - PowerSeries.X : PowerSeries F).constantCoeff ≠ 0 := by
        rwa [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero] at hunit
      rw [MvPowerSeries.eq_inv_iff_mul_eq_one h_c]
      rw [mul_comm]
      exact (Units.mkOfMulEqOne (1 - PowerSeries.X) (PowerSeries.mk 1)
        (Eq.trans (mul_comm _ _) (PowerSeries.mk_one_mul_one_sub_eq_one F))).val_inv
    rw [← h2, h3]
    have h4 : IsUnit (1 - PowerSeries.X : PowerSeries F) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]
      simp
    -- Show rescale preserves inverses
    have h5 : PowerSeries.rescale (-1 : F) ((1 - PowerSeries.X : PowerSeries F)⁻¹) =
        (PowerSeries.rescale (-1 : F) (1 - PowerSeries.X))⁻¹ := by
      have h_f' : IsUnit (PowerSeries.rescale (-1 : F) (1 - PowerSeries.X)) := by
        rw [PowerSeries.isUnit_iff_constantCoeff] at h4 ⊢
        convert h4 using 1
        rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_rescale, pow_zero, one_mul,
          PowerSeries.coeff_zero_eq_constantCoeff]
      have hfc : (1 - PowerSeries.X : PowerSeries F).constantCoeff ≠ 0 := by
        rwa [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero] at h4
      have hfc' : (PowerSeries.rescale (-1 : F) (1 - PowerSeries.X)).constantCoeff ≠ 0 := by
        rwa [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero] at h_f'
      have h : PowerSeries.rescale (-1 : F) (1 - PowerSeries.X) * PowerSeries.rescale (-1 : F) ((1 - PowerSeries.X)⁻¹) = 1 := by
        rw [← map_mul]
        have : (1 - PowerSeries.X) * (1 - PowerSeries.X : PowerSeries F)⁻¹ = 1 := by
          rw [mul_comm]
          exact MvPowerSeries.inv_mul_cancel _ hfc
        rw [this]
        simp
      rw [MvPowerSeries.eq_inv_iff_mul_eq_one hfc']
      rwa [mul_comm]
    rw [h5, h1]
  -- Step 2: Show ((1+X)^{-1})^n = binomialSeries F (-n) by induction
  have h_pow : (1 + PowerSeries.X : PowerSeries F)⁻¹ ^ n =
      PowerSeries.binomialSeries F (-(n : ℤ)) := by
    induction n with
    | zero =>
      simp [PowerSeries.binomialSeries_zero]
    | succ n ih =>
      rw [pow_succ, ih, h_base]
      rw [← PowerSeries.binomialSeries_add]
      congr 1
      omega
  -- Step 3: Convert binomialSeries F (-n) to the explicit formula using Ring.choose_neg
  rw [h_pow]
  ext k
  simp only [PowerSeries.binomialSeries_coeff, PowerSeries.coeff_mk]
  rw [Ring.choose_neg]
  simp only [Int.smul_one_eq_cast]
  have h1 : (Int.negOnePow k • Ring.choose ((n : ℤ) + k - 1) k : ℤ) =
      Int.negOnePow k * Ring.choose ((n : ℤ) + k - 1) k := zsmul_eq_mul _ _
  rw [h1]
  push_cast
  congr 1
  simp [Int.negOnePow]

/-- **Corollary (cor.fps.anti-newton-binom-2)**: For each `n ∈ ℕ`, we have
`(1+x)^{-n} = Σ_{k ∈ ℕ} C(-n, k) * x^k`.
Label: cor.fps.anti-newton-binom-2 -/
@[path]
private lemma fps_onePlusX_pow_neg'
  [Field F]
  [BinomialRing F]
-- given
  (n : ℕ) :
-- imply
  (1 + PowerSeries.X : PowerSeries F)⁻¹ ^ n = PowerSeries.mk fun k => (Ring.choose (-(n : ℤ)) k : F) := by
-- proof
  -- First, note that (Ring.choose (-(n : ℤ)) k : F) means Ring.choose computed in F
  -- with argument -(n : F)
  -- The RHS equals binomialSeries F (-(n : ℤ))
  have h_coeff : PowerSeries.binomialSeries F (-(n : ℤ)) =
      PowerSeries.mk fun k => (Ring.choose (-(n : ℤ)) k : F) := by
    ext k
    simp only [PowerSeries.binomialSeries_coeff, PowerSeries.coeff_mk]
    -- LHS: (Ring.choose (-(n : ℤ)) k : ℤ) • (1 : F)
    -- RHS: Ring.choose (-(n : F)) k
    rw [zsmul_one]
    -- Use map_choose to relate Ring.choose in ℤ to Ring.choose in F
    have h := Ring.map_choose (algebraMap ℤ F) (-(n : ℤ)) k
    simp only [map_neg, map_natCast] at h
    convert h using 2
    norm_cast
  -- binomialSeries F (n : ℤ) = (1 + X)^n
  have h_nat : PowerSeries.binomialSeries F (n : ℤ) =
      (1 + PowerSeries.X : PowerSeries F) ^ n :=
    PowerSeries.binomialSeries_nat (R := ℤ) (A := F) n
  -- binomialSeries satisfies: binomialSeries n * binomialSeries (-n) = 1
  have h_mul : PowerSeries.binomialSeries F (n : ℤ) * PowerSeries.binomialSeries F (-(n : ℤ)) = 1 := by
    rw [← PowerSeries.binomialSeries_add]
    simp
  -- So (1+X)^n * binomialSeries F (-(n : ℤ)) = 1
  rw [h_nat] at h_mul
  -- This means binomialSeries F (-(n : ℤ)) = ((1+X)^n)⁻¹
  have h_const : PowerSeries.constantCoeff ((1 + PowerSeries.X : PowerSeries F) ^ n) ≠ 0 := by
    simp [PowerSeries.constantCoeff_X]
  have h_inv : PowerSeries.binomialSeries F (-(n : ℤ)) =
      Inv.inv ((1 + PowerSeries.X : PowerSeries F) ^ n) := by
    symm
    rwa [PowerSeries.inv_eq_iff_mul_eq_one h_const, mul_comm]
  -- And ((1+X)^n)⁻¹ = ((1+X)⁻¹)^n
  have h_inv_pow : Inv.inv ((1 + PowerSeries.X : PowerSeries F) ^ n) =
      (1 + PowerSeries.X : PowerSeries F)⁻¹ ^ n := by
    have h_const' : (1 + PowerSeries.X : PowerSeries F).constantCoeff ≠ 0 := by
      simp [PowerSeries.constantCoeff_X]
    rw [PowerSeries.inv_eq_iff_mul_eq_one h_const, ← mul_pow]
    have h_inv_mul : (1 + PowerSeries.X : PowerSeries F)⁻¹ * (1 + PowerSeries.X) = 1 :=
      PowerSeries.inv_mul_cancel (1 + PowerSeries.X) h_const'
    rw [h_inv_mul]
    simp
  rw [← h_coeff, h_inv, h_inv_pow]

/-- Helper lemma: coefficient of a natural number cast to PowerSeries. -/
@[path]
private lemma coeff_natCast_fps
  [CommRing R]
-- given
  (k j : ℕ) :
-- imply
  (PowerSeries.coeff k) (↑j : PowerSeries R) = if k = 0 then j else 0 := by
-- proof
  have natcast_eq_smul : (↑j : PowerSeries R) = (j : R) • 1 := by
    induction j with
    | zero => simp
    | succ j ih => simp [ih, add_smul]
  rw [natcast_eq_smul]
  simp only [PowerSeries.coeff_smul, PowerSeries.coeff_one]
  split_ifs with hk <;> simp

/-- **Theorem (thm.fps.newton-binom)**: Newton's binomial formula.
For each `n ∈ ℕ`, we have `(1+x)^n = Σ_{k ∈ ℕ} C(n,k) x^k`.

Note: For non-negative integers, this follows from the standard binomial theorem.
Label: thm.fps.newton-binom -/
@[path]
private lemma fps_newtonBinomial_nat
  [CommRing R]
-- given
  (n : ℕ) :
-- imply
  (1 + PowerSeries.X : PowerSeries R) ^ n = PowerSeries.mk fun k => if k ≤ n then (n.choose k : R) else 0 := by
-- proof
  ext m
  simp only [PowerSeries.coeff_mk]
  rw [add_pow]
  simp only [one_pow, one_mul]
  rw [map_sum]
  conv_lhs =>
    arg 2
    ext x
    rw [PowerSeries.coeff_X_pow_mul']
  simp_rw [coeff_natCast_fps]
  simp only [Nat.cast_ite, Nat.cast_zero]
  if h_m : m ≤ n then
    -- Case m ≤ n: sum has one nonzero term at x = n - m
    simp only [h_m, ↓reduceIte]
    rw [Finset.sum_eq_single (n - m)]
    ·
      -- Main term
      simp only [Nat.sub_sub_self h_m, le_refl, ↓reduceIte, Nat.sub_self]
      rw [Nat.choose_symm h_m]
    ·
      -- Other terms are zero
      intro x hx_mem hx
      if h : n - x ≤ m then
        simp only [h, ↓reduceIte]
        if h2 : m - (n - x) = 0 then
          exfalso
          have heq : n - x = m := by omega
          have hx' : x ≤ n := by
            simp [Finset.mem_range] at hx_mem
            omega
          have : x = n - m := by omega
          exact hx this
        else
          simp [h2]
      else
        simp [h]
    ·
      -- x = n - m is in range
      intro h
      exfalso
      apply h
      rw [Finset.mem_range]
      omega
  else
    -- Case m > n: all terms are zero
    simp only [h_m, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro x hx
    simp [Finset.mem_range] at hx
    simp only [Nat.sub_le_iff_le_add]
    have : m - (n - x) ≠ 0 := by omega
    simp [this]

/-- Newton's binomial formula for negative integer exponents over a field.
The inverse of `(1+x)^n` equals `Σ C(-n,k) x^k`.
Label: thm.fps.newton-binom -/
@[path]
private lemma fps_newtonBinomial_neg
  [Field F]
  [BinomialRing F]
-- given
  (n : ℕ) :
-- imply
  (1 + PowerSeries.X : PowerSeries F)⁻¹ ^ n = PowerSeries.mk fun k => (Ring.choose (-(n : ℤ)) k : F) :=
-- proof
  fps_onePlusX_pow_neg' n

/-- The coefficient of `x^n` in `a/x` is the coefficient of `x^{n+1}` in `a`. -/
@[simp, path]
private lemma PowerSeries_coeff_divByX
  [CommRing K]
  {a : PowerSeries K}
-- given
  (h_a : a.constantCoeff = 0)
  (n : ℕ) :
-- imply
  (a.divByX h_a).coeff n = a.coeff (n + 1) := by
-- proof
  simp [PowerSeries.divByX]

/-- **Proposition (prop.fps.div-by-x-inverts)**: `a = x * b` iff
`a` has zero constant term and `b = a/x`.
Label: prop.fps.div-by-x-inverts -/
@[path]
private lemma fps_eq_X_mul_iff
  [CommRing K]
-- given
  (a b : PowerSeries K) :
-- imply
  a = PowerSeries.X * b ↔ (a.constantCoeff = 0 ∧ ∃ h : a.constantCoeff = 0, b = a.divByX h) := by
-- proof
  constructor
  ·
    intro heq
    constructor
    · simp [heq, PowerSeries.constantCoeff_X]
    ·
      have hconst : a.constantCoeff = 0 := by simp [heq, PowerSeries.constantCoeff_X]
      use hconst
      ext n
      rw [PowerSeries_coeff_divByX]
      rw [heq]
      simp [PowerSeries.coeff_succ_X_mul]
  ·
    intro ⟨hconst, h, heq⟩
    rw [heq]
    ext n
    cases n with
    | zero =>
      simp only [PowerSeries.coeff_zero_eq_constantCoeff, hconst]
      simp [PowerSeries.constantCoeff_X]
    | succ n =>
      simp only [PowerSeries.coeff_succ_X_mul, PowerSeries_coeff_divByX]

/-- `X * b` has zero constant term.
Label: prop.fps.div-by-x-inverts (helper) -/
@[simp, path]
private lemma fps_X_mul_constantCoeff_zero
  [CommRing K]
-- given
  (b : PowerSeries K) :
-- imply
  (PowerSeries.X * b).constantCoeff = 0 := by
-- proof
  simp [PowerSeries.constantCoeff_X]

/-- If `a.constantCoeff = 0`, then `a = X * (a/x)`.
Label: prop.fps.div-by-x-inverts (helper) -/
@[path]
private lemma fps_eq_X_mul_divByX
  [CommRing K]
  {a : PowerSeries K}
-- given
  (h_a : a.constantCoeff = 0) :
-- imply
  a = PowerSeries.X * a.divByX h_a := by
-- proof
  rw [fps_eq_X_mul_iff]
  exact ⟨h_a, h_a, rfl⟩

/-- `(X * b) / X = b`.
Label: prop.fps.div-by-x-inverts (helper) -/
@[path]
private lemma fps_divByX_X_mul
  [CommRing K]
-- given
  (b : PowerSeries K) :
-- imply
  PowerSeries.divByX (PowerSeries.X * b) (fps_X_mul_constantCoeff_zero b) = b := by
-- proof
  ext n
  rw [PowerSeries_coeff_divByX, PowerSeries.coeff_succ_X_mul]

/-- **Lemma (lem.fps.g=xh)**: If an FPS `a` has zero constant term, then
there exists an FPS `h` such that `a = x * h`.
Label: lem.fps.g=xh -/
@[path]
private lemma fps_exists_X_mul_of_constantCoeff_zero
  [CommRing K]
  {a : PowerSeries K}
-- given
  (h_a : a.constantCoeff = 0) :
-- imply
  ∃ h : PowerSeries K, a = PowerSeries.X * h := by
-- proof
  refine ⟨a.divByX h_a, ?_⟩
  ext n
  cases n with
  | zero =>
    simp only [PowerSeries.coeff_zero_eq_constantCoeff, h_a]
    simp
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries_coeff_divByX]

/-- **Lemma (lem.fps.first-n-coeffs-of-xna)**: The first `k` coefficients of `x^k * a` are zero.
Label: lem.fps.first-n-coeffs-of-xna -/
@[path]
private lemma fps_coeff_X_pow_mul_eq_zero
  [CommRing K]
  {k m : ℕ}
-- given
  (a : PowerSeries K)
  (h_m : m < k) :
-- imply
  (PowerSeries.X ^ k * a).coeff m = 0 := by
-- proof
  rw [PowerSeries.coeff_X_pow_mul']
  simp [Nat.not_le.mpr h_m]

/-- **Lemma (lem.fps.muls-of-xn)**: The first `k` coefficients of `f` are zero iff
`f` is a multiple of `x^k`.
Label: lem.fps.muls-of-xn -/
@[path]
private lemma fps_first_k_coeffs_zero_iff_X_pow_dvd
  [CommRing K]
-- given
  (k : ℕ)
  (f : PowerSeries K) :
-- imply
  (∀ m < k, f.coeff m = 0) ↔ PowerSeries.X ^ k ∣ f :=
-- proof
  PowerSeries.X_pow_dvd_iff.symm

/-- **Lemma (lem.fps.prod.irlv.fg)**: If the first `n+1` coefficients of `f` and `g` agree,
then the first `n+1` coefficients of `a*f` and `a*g` agree.
Label: lem.fps.prod.irlv.fg -/
@[path]
private lemma fps_coeff_mul_eq_of_coeff_eq
  [CommRing K]
  {f g : PowerSeries K}
  {n : ℕ}
-- given
  (a : PowerSeries K)
  (h : ∀ m ≤ n, f.coeff m = g.coeff m) :
-- imply
  ∀ m ≤ n, (a * f).coeff m = (a * g).coeff m := by
-- proof
  intro m h_m
  simp only [PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro ⟨i, j⟩ hij
  -- For (i, j) in antidiagonal m, we have i + j = m
  simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hij
  -- So j ≤ m ≤ n
  have hj : j ≤ n := by omega
  rw [h j hj]

/-- **Lemma (lem.fps.prod.irlv.mul)**: If `v` is a multiple of `u`, and the first `n+1`
coefficients of `u` are zero, then the first `n+1` coefficients of `v` are zero.
Label: lem.fps.prod.irlv.mul -/
@[path]
private lemma fps_coeff_zero_of_multiple
  [CommRing K]
  {u v : PowerSeries K}
  {n : ℕ}
-- given
  (h_dvd : u ∣ v)
  (h_u : ∀ m ≤ n, u.coeff m = 0) :
-- imply
  ∀ m ≤ n, v.coeff m = 0 := by
-- proof
  intro m h_m
  -- Since u ∣ v, there exists a such that v = u * a
  obtain ⟨a, hva⟩ := h_dvd
  rw [hva, PowerSeries.coeff_mul]
  -- The coefficient is a sum over antidiagonal m
  apply Finset.sum_eq_zero
  intro p hp
  -- p is in antidiagonal m means p.1 + p.2 = m
  simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  -- Since p.1 + p.2 = m ≤ n, we have p.1 ≤ n
  have hp1 : p.1 ≤ n := by omega
  -- So u.coeff p.1 = 0
  rw [h_u p.1 hp1, zero_mul]

/-- **Lemma (lem.fps.prod.irlv.cong-mul)**: If the first `n+1` coefficients of `a` and `b`
agree, and the first `n+1` coefficients of `c` and `d` agree, then the first `n+1`
coefficients of `a*c` and `b*d` agree.
Label: lem.fps.prod.irlv.cong-mul -/
@[path]
private lemma fps_coeff_mul_eq_of_both_coeff_eq
  [CommRing K]
  {a b c d : PowerSeries K}
  {n : ℕ}
-- given
  (h_ab : ∀ m ≤ n, a.coeff m = b.coeff m)
  (h_cd : ∀ m ≤ n, c.coeff m = d.coeff m) :
-- imply
  ∀ m ≤ n, (a * c).coeff m = (b * d).coeff m := by
-- proof
  intro m h_m
  -- Step 1: (a * c).coeff m = (a * d).coeff m
  have step1 : (a * c).coeff m = (a * d).coeff m := fps_coeff_mul_eq_of_coeff_eq (f := c) (g := d) (n := n) a h_cd m h_m
  -- Step 2: (a * d).coeff m = (b * d).coeff m
  -- We need to use commutativity: a * d = d * a, b * d = d * b
  have step2_aux : (d * a).coeff m = (d * b).coeff m := fps_coeff_mul_eq_of_coeff_eq (f := a) (g := b) (n := n) d h_ab m h_m
  have step2 : (a * d).coeff m = (b * d).coeff m := by
    rwa [mul_comm a d, mul_comm b d]
  -- Combine
  rw [step1, step2]


/--
[AlgebraicCombinatorics.inverse_unique](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev AlgebraicCombinatorics.inverse_unique := @_root_.main

/--
[AlgebraicCombinatorics.inverse_unique_of_isUnit](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev AlgebraicCombinatorics.inverse_unique_of_isUnit := @_root_.inverse_unique_of_isUnit

/--
[AlgebraicCombinatorics.fracs1_inv_eq_one_mul_inv](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev AlgebraicCombinatorics.fracs1_inv_eq_one_mul_inv := @_root_.fracs1_inv_eq_one_mul_inv

/--
[AlgebraicCombinatorics.fracs1_isUnit_mul](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev AlgebraicCombinatorics.fracs1_isUnit_mul := @_root_.fracs1_isUnit_mul

/--
[AlgebraicCombinatorics.fracs1_mul_inv_rev](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev AlgebraicCombinatorics.fracs1_mul_inv_rev := @_root_.fracs1_mul_inv_rev

/--
[AlgebraicCombinatorics.fracs1_mul_inv_comm](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev AlgebraicCombinatorics.fracs1_mul_inv_comm := @_root_.fracs1_mul_inv_comm

/--
[AlgebraicCombinatorics.fracs1_zpow_neg_eq_inv_zpow](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev AlgebraicCombinatorics.fracs1_zpow_neg_eq_inv_zpow := @_root_.fracs1_zpow_neg_eq_inv_zpow

/--
[AlgebraicCombinatorics.fracs1_zpow_neg_eq_zpow_inv](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev AlgebraicCombinatorics.fracs1_zpow_neg_eq_zpow_inv := @_root_.fracs1_zpow_neg_eq_zpow_inv

/--
[AlgebraicCombinatorics.fracs1_zpow_add](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev AlgebraicCombinatorics.fracs1_zpow_add := @_root_.fracs1_zpow_add

/--
[AlgebraicCombinatorics.fracs1_mul_zpow](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev AlgebraicCombinatorics.fracs1_mul_zpow := @_root_.fracs1_mul_zpow

/--
[AlgebraicCombinatorics.fracs1_zpow_mul](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev AlgebraicCombinatorics.fracs1_zpow_mul := @_root_.fracs1_zpow_mul

/--
[AlgebraicCombinatorics.fracs1_div_add_div](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev AlgebraicCombinatorics.fracs1_div_add_div := @_root_.fracs1_div_add_div

/--
[AlgebraicCombinatorics.fracs1_div_mul_div](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev AlgebraicCombinatorics.fracs1_div_mul_div := @_root_.fracs1_div_mul_div

/--
[AlgebraicCombinatorics.fracs1_div_eq_iff](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev AlgebraicCombinatorics.fracs1_div_eq_iff := @_root_.fracs1_div_eq_iff

/--
[AlgebraicCombinatorics.fps_invertible_iff_constantCoeff](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev AlgebraicCombinatorics.fps_invertible_iff_constantCoeff := @_root_.fps_invertible_iff_constantCoeff

/--
[AlgebraicCombinatorics.fps_invertible_iff_constantCoeff_ne_zero](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev AlgebraicCombinatorics.fps_invertible_iff_constantCoeff_ne_zero := @_root_.fps_invertible_iff_constantCoeff_ne_zero

/--
[AlgebraicCombinatorics.fps_inv_coeff_zero](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev AlgebraicCombinatorics.fps_inv_coeff_zero := @_root_.fps_inv_coeff_zero

/--
[AlgebraicCombinatorics.fps_inv_coeff_succ](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev AlgebraicCombinatorics.fps_inv_coeff_succ := @_root_.fps_inv_coeff_succ

/--
[AlgebraicCombinatorics.fps_isUnit_inv_eq_inv](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev AlgebraicCombinatorics.fps_isUnit_inv_eq_inv := @_root_.fps_isUnit_inv_eq_inv

/--
[AlgebraicCombinatorics.fps_inv_coeff_zero_isUnit](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev AlgebraicCombinatorics.fps_inv_coeff_zero_isUnit := @_root_.fps_inv_coeff_zero_isUnit

/--
[AlgebraicCombinatorics.fps_inv_coeff_succ_isUnit](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev AlgebraicCombinatorics.fps_inv_coeff_succ_isUnit := @_root_.fps_inv_coeff_succ_isUnit

/--
[AlgebraicCombinatorics.fps_onePlusX_isUnit](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev AlgebraicCombinatorics.fps_onePlusX_isUnit := @_root_.fps_onePlusX_isUnit

/--
[AlgebraicCombinatorics.fps_onePlusX_inv](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev AlgebraicCombinatorics.fps_onePlusX_inv := @_root_.fps_onePlusX_inv

/--
[AlgebraicCombinatorics.binomUpperNegation](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev AlgebraicCombinatorics.binomUpperNegation := @_root_.binomUpperNegation

/--
[AlgebraicCombinatorics.binomUpperNegation_int](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev AlgebraicCombinatorics.binomUpperNegation_int := @_root_.binomUpperNegation_int

/--
[AlgebraicCombinatorics.fps_onePlusX_pow_neg](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev AlgebraicCombinatorics.fps_onePlusX_pow_neg := @_root_.fps_onePlusX_pow_neg

/--
[AlgebraicCombinatorics.fps_onePlusX_pow_neg'](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev AlgebraicCombinatorics.fps_onePlusX_pow_neg' := @_root_.fps_onePlusX_pow_neg'

/--
[AlgebraicCombinatorics.coeff_natCast_fps](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev AlgebraicCombinatorics.coeff_natCast_fps := @_root_.coeff_natCast_fps

/--
[AlgebraicCombinatorics.fps_newtonBinomial_nat](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev AlgebraicCombinatorics.fps_newtonBinomial_nat := @_root_.fps_newtonBinomial_nat

/--
[AlgebraicCombinatorics.fps_newtonBinomial_neg](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev AlgebraicCombinatorics.fps_newtonBinomial_neg := @_root_.fps_newtonBinomial_neg

/--
[AlgebraicCombinatorics.PowerSeries.coeff_divByX](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev AlgebraicCombinatorics.PowerSeries.coeff_divByX := @_root_.PowerSeries_coeff_divByX

/--
[AlgebraicCombinatorics.fps_eq_X_mul_iff](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev AlgebraicCombinatorics.fps_eq_X_mul_iff := @_root_.fps_eq_X_mul_iff

/--
[AlgebraicCombinatorics.fps_X_mul_constantCoeff_zero](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev AlgebraicCombinatorics.fps_X_mul_constantCoeff_zero := @_root_.fps_X_mul_constantCoeff_zero

/--
[AlgebraicCombinatorics.fps_eq_X_mul_divByX](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev AlgebraicCombinatorics.fps_eq_X_mul_divByX := @_root_.fps_eq_X_mul_divByX

/--
[AlgebraicCombinatorics.fps_divByX_X_mul](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev AlgebraicCombinatorics.fps_divByX_X_mul := @_root_.fps_divByX_X_mul

/--
[AlgebraicCombinatorics.fps_exists_X_mul_of_constantCoeff_zero](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev AlgebraicCombinatorics.fps_exists_X_mul_of_constantCoeff_zero := @_root_.fps_exists_X_mul_of_constantCoeff_zero

/--
[AlgebraicCombinatorics.fps_coeff_X_pow_mul_eq_zero](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev AlgebraicCombinatorics.fps_coeff_X_pow_mul_eq_zero := @_root_.fps_coeff_X_pow_mul_eq_zero

/--
[AlgebraicCombinatorics.fps_first_k_coeffs_zero_iff_X_pow_dvd](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev AlgebraicCombinatorics.fps_first_k_coeffs_zero_iff_X_pow_dvd := @_root_.fps_first_k_coeffs_zero_iff_X_pow_dvd

/--
[AlgebraicCombinatorics.fps_coeff_mul_eq_of_coeff_eq](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev AlgebraicCombinatorics.fps_coeff_mul_eq_of_coeff_eq := @_root_.fps_coeff_mul_eq_of_coeff_eq

/--
[AlgebraicCombinatorics.fps_coeff_zero_of_multiple](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev AlgebraicCombinatorics.fps_coeff_zero_of_multiple := @_root_.fps_coeff_zero_of_multiple

/--
[AlgebraicCombinatorics.fps_coeff_mul_eq_of_both_coeff_eq](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev AlgebraicCombinatorics.fps_coeff_mul_eq_of_both_coeff_eq := @_root_.fps_coeff_mul_eq_of_both_coeff_eq

/--
[DividingFPS](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev inverse_unique_eq := @_root_.main

/--
[DividingFPS](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev inverse_unique_of_is_unit_eq := @_root_.inverse_unique_of_isUnit

/--
[DividingFPS](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev fracs1_inv_eq_one_mul_inv_eq := @_root_.fracs1_inv_eq_one_mul_inv

/--
[DividingFPS](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev fracs1_is_unit_mul_is := @_root_.fracs1_isUnit_mul

/--
[DividingFPS](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev fracs1_mul_inv_rev_eq := @_root_.fracs1_mul_inv_rev

/--
[DividingFPS](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev fracs1_mul_inv_comm_eq := @_root_.fracs1_mul_inv_comm

/--
[DividingFPS](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev fracs1_zpow_neg_eq_inv_zpow_eq := @_root_.fracs1_zpow_neg_eq_inv_zpow

/--
[DividingFPS](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev fracs1_zpow_neg_eq_zpow_inv_eq := @_root_.fracs1_zpow_neg_eq_zpow_inv

/--
[DividingFPS](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev fracs1_zpow_add_eq := @_root_.fracs1_zpow_add

/--
[DividingFPS](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev fracs1_mul_zpow_eq := @_root_.fracs1_mul_zpow

/--
[DividingFPS](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev fracs1_zpow_mul_eq := @_root_.fracs1_zpow_mul

/--
[DividingFPS](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev fracs1_div_add_div_eq := @_root_.fracs1_div_add_div

/--
[DividingFPS](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev fracs1_div_mul_div_eq := @_root_.fracs1_div_mul_div

/--
[DividingFPS](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev pv_fracs1_div_eq_iff := @_root_.fracs1_div_eq_iff

/--
[DividingFPS](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev fps_invertible_iff_constant_coeff_iff := @_root_.fps_invertible_iff_constantCoeff

/--
[DividingFPS](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev fps_invertible_iff_constant_coeff_ne_zero_iff := @_root_.fps_invertible_iff_constantCoeff_ne_zero

/--
[DividingFPS](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev fps_inv_coeff_zero_eq := @_root_.fps_inv_coeff_zero

/--
[DividingFPS](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev fps_inv_coeff_succ_eq := @_root_.fps_inv_coeff_succ

/--
[DividingFPS](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev fps_is_unit_inv_eq_inv_eq := @_root_.fps_isUnit_inv_eq_inv

/--
[DividingFPS](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev fps_inv_coeff_zero_is_unit_eq := @_root_.fps_inv_coeff_zero_isUnit

/--
[DividingFPS](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev fps_inv_coeff_succ_is_unit_eq := @_root_.fps_inv_coeff_succ_isUnit

/--
[DividingFPS](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev fps_one_plus_x_is_unit_is := @_root_.fps_onePlusX_isUnit

/--
[DividingFPS](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev fps_one_plus_x_inv_eq := @_root_.fps_onePlusX_inv

/--
[DividingFPS](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev binom_upper_negation_eq := @_root_.binomUpperNegation

/--
[DividingFPS](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev binom_upper_negation_int_eq := @_root_.binomUpperNegation_int

/--
[DividingFPS](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev fps_one_plus_x_pow_neg_eq := @_root_.fps_onePlusX_pow_neg

/--
[DividingFPS](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev fps_one_plus_x_pow_neg'_eq := @_root_.fps_onePlusX_pow_neg'

/--
[DividingFPS](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev fps_newton_binomial_nat_le := @_root_.fps_newtonBinomial_nat

/--
[DividingFPS](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev fps_newton_binomial_neg_eq := @_root_.fps_newtonBinomial_neg

/--
[DividingFPS](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev power_series_coeff_div_by_x_eq := @_root_.PowerSeries_coeff_divByX

/--
[DividingFPS](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev fps_eq_x_mul_iff := @_root_.fps_eq_X_mul_iff

/--
[DividingFPS](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev fps_x_mul_constant_coeff_zero_eq := @_root_.fps_X_mul_constantCoeff_zero

/--
[DividingFPS](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev fps_eq_x_mul_div_by_x_eq := @_root_.fps_eq_X_mul_divByX

/--
[DividingFPS](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev fps_div_by_x_x_mul_eq := @_root_.fps_divByX_X_mul

/--
[DividingFPS](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev fps_exists_x_mul_of_constant_coeff_zero_eq := @_root_.fps_exists_X_mul_of_constantCoeff_zero

/--
[DividingFPS](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev fps_coeff_x_pow_mul_eq_zero_eq := @_root_.fps_coeff_X_pow_mul_eq_zero

/--
[DividingFPS](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev fps_first_k_coeffs_zero_iff_x_pow_dvd_iff := @_root_.fps_first_k_coeffs_zero_iff_X_pow_dvd

/--
[DividingFPS](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev pv_fps_coeff_mul_eq_of_coeff_eq := @_root_.fps_coeff_mul_eq_of_coeff_eq

/--
[DividingFPS](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev fps_coeff_zero_of_multiple_le := @_root_.fps_coeff_zero_of_multiple

/--
[DividingFPS](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev pv_fps_coeff_mul_eq_of_both_coeff_eq := @_root_.fps_coeff_mul_eq_of_both_coeff_eq

/--
[DividingFPS](https://github.com/facebookresearch/algebraic-combinatorics/blob/main/AlgebraicCombinatorics/DividingFPS.lean)
-/
public abbrev pv_coeff_natCast_fps := @_root_.coeff_natCast_fps


-- created on 2026-12-25
