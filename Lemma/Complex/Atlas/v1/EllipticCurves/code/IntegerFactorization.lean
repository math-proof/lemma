module
public import Initialize.Tactic.Attr.Basic
public import Notation.Algebra.Power
public import Def.v1.Atlas.EllipticCurves.code.IntegerFactorization.Part4
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option maxHeartbeats 800000
set_option linter.style.nameCheck false
open Nat Real Filter Asymptotics Finset PollardPM1


/--
[isSmooth_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
@[path]
private lemma isSmooth_iff_path
  {B n : ℕ} :
-- imply
  IsSmooth B n ↔ n ≠ 0 ∧ ∀ p ∈ n.primeFactorsList, p ≤ B := by
-- proof
  simp only [IsSmooth, Nat.smoothNumbers, Set.mem_ofPred_eq, Nat.lt_add_one_iff]

/--
[mem_factorBase_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
@[path]
private lemma mem_factorBase_iff_path
  {q B : ℕ} :
-- imply
  q ∈ factorBase B ↔ q ≤ B ∧ q.Prime := by
-- proof
  simp only [factorBase, Nat.mem_primesBelow, Nat.lt_add_one_iff]

/--
[dlog_mul](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
@[path]
private lemma dlog_mul_path
  [CommGroup G]
  {g x y : G} {n : ℕ}
-- given
  (h_g : ∀ x : G, x ∈ Subgroup.zpowers g)
  (h_n : Nat.card G = n) :
-- imply
  dlog h_g h_n (x * y) = dlog h_g h_n x + dlog h_g h_n y := by
-- proof
  simp only [dlog, map_mul]; rfl

/--
[dlog_inv](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
@[path]
private lemma dlog_inv_path
  [CommGroup G]
  {g x : G} {n : ℕ}
-- given
  (h_g : ∀ x : G, x ∈ Subgroup.zpowers g)
  (h_n : Nat.card G = n) :
-- imply
  dlog h_g h_n x⁻¹ = -dlog h_g h_n x := by
-- proof
  simp only [dlog, map_inv]; rfl

/--
[dlog_zpow_g](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
@[path]
private lemma dlog_zpow_g_path
  [CommGroup G]
  {g : G} {n : ℕ} {i : ℤ}
-- given
  (h_g : ∀ x : G, x ∈ Subgroup.zpowers g)
  (h_n : Nat.card G = n) :
-- imply
  dlog h_g h_n (g ^ i) = (i : ZMod n) := by
-- proof
  simp [dlog, zmodMulEquivOfGenerator_symm_apply_zpow]

/--
[dlog_zpow](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
@[path]
private lemma dlog_zpow_path
  [CommGroup G]
  {g x : G} {n : ℕ} {k : ℤ}
-- given
  (h_g : ∀ x : G, x ∈ Subgroup.zpowers g)
  (h_n : Nat.card G = n) :
-- imply
  dlog h_g h_n (x ^ k) = (k : ZMod n) * dlog h_g h_n x := by
-- proof
  unfold dlog
  rw [map_zpow]
  show (k : ℤ) • Multiplicative.toAdd ((zmodMulEquivOfGenerator h_g h_n).symm x) = _
  simp [zsmul_eq_mul]

/--
[dlog_prod](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
@[path]
private lemma dlog_prod_path
  [CommGroup G]
  {g : G} {n : ℕ} {S : Finset ℕ} {f : ℕ → G}
-- given
  (h_g : ∀ x : G, x ∈ Subgroup.zpowers g)
  (h_n : Nat.card G = n) :
-- imply
  dlog h_g h_n (∏ q ∈ S, f q) = ∑ q ∈ S, dlog h_g h_n (f q) := by
-- proof
  induction S using Finset.induction_on with
  | empty => simp [dlog, map_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, dlog_mul_path, Finset.sum_insert ha, ih]

/--
[dlog_generator](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
@[path]
private lemma dlog_generator_path
  [CommGroup G]
  {g : G} {n : ℕ}
-- given
  (h_g : ∀ x : G, x ∈ Subgroup.zpowers g)
  (h_n : Nat.card G = n) :
-- imply
  dlog h_g h_n g = (1 : ZMod n) := by
-- proof
  have := dlog_zpow_g_path h_g h_n (i := (1 : ℤ))
  simp at this
  exact this

/--
[dlog_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
@[path]
private lemma dlog_one_path
  [CommGroup G]
  {g : G} {n : ℕ}
-- given
  (h_g : ∀ x : G, x ∈ Subgroup.zpowers g)
  (h_n : Nat.card G = n) :
-- imply
  dlog h_g h_n (1 : G) = (0 : ZMod n) := by
-- proof
  have := dlog_zpow_g_path h_g h_n (i := (0 : ℤ))
  simp at this
  exact this

/--
[index_calculus_relation](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
@[path]
private lemma index_calculus_relation_path
  [CommGroup G]
  {g b : G}
  {n : ℕ}
  {S : Finset ℕ}
  {f : ℕ → G}
  {e_exps : ℕ → ℤ}
  {e : ℤ}
-- given
  (h_g : ∀ x : G, x ∈ Subgroup.zpowers g)
  (h_n : Nat.card G = n)
  (h_fact : g ^ e * b⁻¹ = ∏ q ∈ S, f q ^ e_exps q) :
-- imply
  (∑ q ∈ S, (e_exps q : ZMod n) * dlog h_g h_n (f q)) + dlog h_g h_n b = (e : ZMod n) := by
-- proof
  have h1 : dlog h_g h_n (g ^ e * b⁻¹) = dlog h_g h_n (∏ q ∈ S, f q ^ e_exps q) := by
    rw [h_fact]
  rw [dlog_mul_path, dlog_inv_path, dlog_zpow_g_path, dlog_prod_path] at h1
  simp_rw [dlog_zpow_path] at h1
  linear_combination -h1

/--
[le_foldl_max_init](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
@[path]
private lemma le_foldl_max_init
  {l : List ℕ}
  {i_init : ℕ} :
-- imply
  i_init ≤ l.foldl max i_init := by
-- proof
  induction l generalizing i_init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl]
    exact le_trans (le_max_left i_init x) ih

/--
[le_foldl_max_of_mem_list](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
@[path]
private lemma le_foldl_max_of_mem_list
  {l : List ℕ}
  {x i_init : ℕ}
-- given
  (h_x : x ∈ l) :
-- imply
  x ≤ l.foldl max i_init := by
-- proof
  induction l generalizing i_init with
  | nil => exact absurd h_x List.not_mem_nil
  | cons head tail ih =>
    simp only [List.foldl]
    obtain rfl | h_x' := List.mem_cons.mp h_x
    · exact le_trans (le_max_right i_init x) le_foldl_max_init
    · exact ih h_x'

/--
[isBSmooth_largestPrimeFactor](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
@[path]
private lemma isBSmooth_largestPrimeFactor
  {n : ℕ}
-- given
  (h_n : n ≠ 0) :
-- imply
  IsBSmooth (largestPrimeFactor n) n :=
-- proof
  ⟨h_n, fun _ h_p => le_foldl_max_of_mem_list (i_init := 0) h_p⟩

/--
[foldl_max_le_of_init_and_elems](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
@[path]
private lemma foldl_max_le_of_init_and_elems
  {l : List ℕ}
  {i_init B : ℕ}
-- given
  (h_init : i_init ≤ B)
  (h : ∀ x ∈ l, x ≤ B) :
-- imply
  l.foldl max i_init ≤ B := by
-- proof
  induction l generalizing i_init with
  | nil => simpa [List.foldl]
  | cons a as ih =>
    simp only [List.foldl]
    apply ih (max_le h_init (h a List.mem_cons_self))
    intro x h_x
    exact h x (List.mem_cons_of_mem a h_x)

/--
[factorization_le_clog](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
@[path]
private lemma factorization_le_clog
  {q n N : ℕ}
-- given
  (h_q : q > 1)
  (h_n : n ≠ 0)
  (h_nN : n < N) :
-- imply
  n.factorization q ≤ Nat.clog q N :=
-- proof
  le_of_lt ((Nat.lt_clog_iff_pow_lt h_q).mpr
    (lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero h_n) (Nat.ordProj_dvd n q)) h_nN))

/--
[smoothExponent_pos](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
@[path]
private lemma smoothExponent_pos
  {N B : ℕ} :
-- imply
  0 < smoothExponent N B := by
-- proof
  unfold smoothExponent
  apply Finset.prod_pos
  intro ℓ h_l
  exact Nat.pos_of_ne_zero (pow_ne_zero _ (Nat.Prime.pos (Nat.mem_primesBelow.mp h_l).2).ne')

/--
[prime_not_dvd_smoothExponent](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
@[path]
private lemma prime_not_dvd_smoothExponent
  {q N B : ℕ}
-- given
  (h_q : Nat.Prime q)
  (h_qB : B < q) :
-- imply
  ¬(q ∣ smoothExponent N B) := by
-- proof
  unfold smoothExponent
  apply h_q.prime.not_dvd_finsetProd (g := fun ℓ => ℓ ^ Nat.clog ℓ N)
  intro ℓ h_l
  rw [Nat.mem_primesBelow] at h_l
  intro h_dvd
  have h_lq : ℓ ≠ q := by
    intro heq
    subst heq
    exact Nat.not_lt_of_ge (Nat.le_of_lt_succ h_l.1) h_qB
  have h_q_dvd_ℓ : q ∣ ℓ := h_q.prime.dvd_of_dvd_pow h_dvd
  obtain h | h := h_l.2.eq_one_or_self_of_dvd q h_q_dvd_ℓ
  · exact h_q.ne_one h
  · exact h_lq h.symm

/--
[dvd_smoothExponent_of_isBSmooth](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
@[path]
private lemma dvd_smoothExponent_of_isBSmooth
  {n N B : ℕ}
-- given
  (h_smooth : IsBSmooth B n)
  (h_nN : n < N) :
-- imply
  n ∣ smoothExponent N B := by
-- proof
  rw [← Nat.factorization_le_iff_dvd h_smooth.1 (smoothExponent_pos (N := N) (B := B)).ne']
  rw [Finsupp.le_iff]
  intro q h_q_supp
  rw [Nat.support_factorization] at h_q_supp
  have h_q_prime : Nat.Prime q := Nat.prime_of_mem_primeFactors h_q_supp
  have h_q_supp' : q ∈ n.primeFactorsList :=
    Nat.mem_primeFactors_iff_mem_primeFactorsList.mp h_q_supp
  have h_qB : q ≤ B := h_smooth.2 q h_q_supp'
  have h_dvd : q ^ Nat.clog q N ∣ smoothExponent N B :=
    Finset.dvd_prod_of_mem _ (by rw [Nat.mem_primesBelow]; exact ⟨by omega, h_q_prime⟩)
  apply le_trans (factorization_le_clog h_q_prime.one_lt h_smooth.1 h_nN)
  have := (Nat.factorization_le_iff_dvd
    (pow_ne_zero _ h_q_prime.pos.ne') (smoothExponent_pos (N := N) (B := B)).ne').mpr h_dvd
  have h := this q
  rwa [h_q_prime.factorization_pow, Finsupp.single_apply, ite_eq_left rfl] at h

/--
[pow_smoothExponent_eq_one_mod](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
@[path]
private lemma pow_smoothExponent_eq_one_mod
  {p N B : ℕ}
  {u : (ZMod p)ˣ}
-- given
  (h_p : Nat.Prime p)
  (h_smooth : IsBSmooth B (p - 1))
  (h_nN : p - 1 < N) :
-- imply
  (u : ZMod p) ^ smoothExponent N B = 1 := by
-- proof
  have h_dvd : p.totient ∣ smoothExponent N B := by
    rw [Nat.totient_prime h_p]
    exact dvd_smoothExponent_of_isBSmooth h_smooth h_nN
  obtain ⟨k, hk⟩ := h_dvd
  rw [hk, pow_mul, ← Units.val_pow_eq_pow_val, ZMod.pow_totient, Units.val_one, one_pow]

/--
[gcd_proper_divisor](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
@[path]
private lemma gcd_proper_divisor
  {n N p q : ℕ}
-- given
  (h_pN : p ∣ N)
  (h_qN : q ∣ N)
  (h_p : Nat.Prime p)
  (h_pn : p ∣ n)
  (h_qn : ¬(q ∣ n))
  (h_N : N > 1) :
-- imply
  1 < Nat.gcd n N ∧ Nat.gcd n N < N := by
-- proof
  constructor
  ·
    have : p ∣ Nat.gcd n N := Nat.dvd_gcd h_pn h_pN
    exact lt_of_lt_of_le h_p.one_lt (Nat.le_of_dvd (n.gcd_pos_of_pos_right (by omega)) this)
  ·
    have h_gcd_dvd_N : Nat.gcd n N ∣ N := Nat.gcd_dvd_right n N
    have h_gcd_dvd_n : Nat.gcd n N ∣ n := Nat.gcd_dvd_left n N
    apply lt_of_le_of_ne (Nat.le_of_dvd (lt_trans zero_lt_one h_N) h_gcd_dvd_N)
    intro heq
    rw [heq] at h_gcd_dvd_n
    exact h_qn (dvd_trans h_qN h_gcd_dvd_n)

/--
[smoothExponent_dvd_of_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
@[path]
private lemma smoothExponent_dvd_of_le
  {N B₁ B₂ : ℕ}
-- given
  (h : B₁ ≤ B₂) :
-- imply
  smoothExponent N B₁ ∣ smoothExponent N B₂ := by
-- proof
  unfold smoothExponent
  apply Finset.prod_dvd_prod_of_subset
  intro ℓ h_l
  rw [Nat.mem_primesBelow] at h_l ⊢
  exact ⟨lt_of_lt_of_le h_l.1 (Nat.add_le_add_right h 1), h_l.2⟩

/--
[list_foldl_max_mem_or_eq_init](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
@[path]
private lemma list_foldl_max_mem_or_eq_init :
-- imply
  ∀ (l : List ℕ) (i_init : ℕ), l.foldl max i_init ∈ l ∨ l.foldl max i_init = i_init := by
-- proof
  intro l
  induction l with
  | nil =>
    intro i_init
    right
    rfl
  | cons a as ih =>
    intro i_init
    simp only [List.foldl]
    obtain h | h := ih (max i_init a)
    ·
      left
      exact List.mem_cons_of_mem a h
    ·
      rw [h]
      obtain hlt | hle := lt_or_ge a i_init
      ·
        right
        omega
      ·
        left
        simp only [max_eq_right hle]
        exact List.Mem.head as

/--
[largestPrimeFactor_mem_primeFactorsList](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
@[path]
private lemma largestPrimeFactor_mem_primeFactorsList
  {n : ℕ}
-- given
  (h : Nat.Prime (largestPrimeFactor n)) :
-- imply
  largestPrimeFactor n ∈ n.primeFactorsList := by
-- proof
  unfold largestPrimeFactor at h ⊢
  obtain hm | hm := list_foldl_max_mem_or_eq_init n.primeFactorsList 0
  · exact hm
  ·
    rw [hm] at h
    exact absurd h (by decide)

/--
[largestPrimeFactor_dvd](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
@[path]
private lemma largestPrimeFactor_dvd
  {n : ℕ}
-- given
  (h : Nat.Prime (largestPrimeFactor n))
  (h_n : n ≠ 0) :
-- imply
  largestPrimeFactor n ∣ n :=
-- proof
  ((Nat.mem_primeFactorsList h_n).mp (largestPrimeFactor_mem_primeFactorsList h)).2

/--
[card_mth_roots_mul_largest_prime_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
@[path]
private lemma card_mth_roots_mul_largest_prime_le
  {q m : ℕ}
-- given
  (h_q : Nat.Prime q)
  (h_lq_prime : Nat.Prime (largestPrimeFactor (q - 1)))
  (h_lq_not_dvd : ¬(largestPrimeFactor (q - 1) ∣ m)) :
-- imply
  Nat.card ↥(powMonoidHom (α := (ZMod q)ˣ) m).ker * largestPrimeFactor (q - 1) ≤ q - 1 := by
-- proof
  have : IsCyclic (ZMod q)ˣ := ZMod.isCyclic_units_prime h_q
  rw [IsCyclic.card_powMonoidHom_ker]
  have h_qm1_ne : q - 1 ≠ 0 := Nat.sub_ne_zero_of_lt h_q.one_lt
  have h_card : Nat.card (ZMod q)ˣ = q - 1 := by
    have : Fact q.Prime := ⟨h_q⟩
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime h_q]
  rw [h_card]
  have h_gcd_dvd : (q - 1).gcd m ∣ q - 1 := Nat.gcd_dvd_left _ _
  have h_not_dvd_gcd : ¬(largestPrimeFactor (q - 1) ∣ (q - 1).gcd m) :=
    fun h => h_lq_not_dvd (dvd_trans h (Nat.gcd_dvd_right _ _))
  apply Nat.le_of_dvd (Nat.pos_of_ne_zero h_qm1_ne)
  apply Nat.Coprime.mul_dvd_of_dvd_of_dvd _ h_gcd_dvd
    (largestPrimeFactor_dvd h_lq_prime h_qm1_ne)
  rwa [Nat.coprime_comm, h_lq_prime.coprime_iff_not_dvd]

/--
[largestPrimeFactor_prime_of_pos](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
@[path]
private lemma largestPrimeFactor_prime_of_pos
  {n : ℕ}
-- given
  (h : largestPrimeFactor n > 0) :
-- imply
  Nat.Prime (largestPrimeFactor n) := by
-- proof
  unfold largestPrimeFactor at h ⊢
  obtain hm | hm := list_foldl_max_mem_or_eq_init n.primeFactorsList 0
  · exact Nat.prime_of_mem_primeFactorsList hm
  · omega

/--
[shortWeierstrass_Δ](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)

`-16 (4 a³ + 27 b²) = -16 · ecmDiscriminant a b`.
-/
@[path]
private lemma shortWeierstrass_Δ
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
[ECMCurveParams.point_on_curve](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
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
[ecmSmoothExponent_bound_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
@[path]
private lemma ecmSmoothExponent_bound_le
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
[ecmSmoothExponent_bound_lt](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
@[path]
private lemma ecmSmoothExponent_bound_lt
  {ℓ M : ℕ}
-- given
  (h_l : ℓ > 1) :
-- imply
  (Nat.sqrt M + 1)² < ℓ ^ ecmSmoothExponent ℓ M := by
-- proof
  simp only [ecmSmoothExponent]
  exact Nat.lt_pow_succ_log_self h_l _

/--
[ecmSmoothScalar_pos](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
@[path]
private lemma ecmSmoothScalar_pos
  {B M : ℕ} :
-- imply
  0 < ecmSmoothScalar B M := by
-- proof
  apply Finset.prod_pos
  intro ℓ h_l
  exact Nat.pos_of_ne_zero (pow_ne_zero _ (Finset.mem_filter.mp h_l).2.ne_zero)

/--
[ecmSmoothScalar_smooth](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
@[path]
private lemma ecmSmoothScalar_smooth
  {B M : ℕ} :
-- imply
  ecmSmoothScalar B M ∈ Nat.smoothNumbers B := by
-- proof
  rw [Nat.mem_smoothNumbers]
  constructor
  · exact (ecmSmoothScalar_pos (B := B) (M := M)).ne'
  ·
    intro q h_q
    rw [Nat.mem_primeFactorsList (ecmSmoothScalar_pos (B := B) (M := M)).ne'] at h_q
    obtain ⟨h_qp, h_q_dvd⟩ := h_q
    simp only [ecmSmoothScalar] at h_q_dvd
    rw [h_qp.prime.dvd_finsetProd_iff (fun ℓ => ℓ ^ ecmSmoothExponent ℓ M)] at h_q_dvd
    obtain ⟨ℓ, h_l_mem, h_q_dvd_pow⟩ := h_q_dvd
    rw [Finset.mem_filter, Finset.mem_range] at h_l_mem
    have h_q_dvd_ℓ := h_qp.dvd_of_dvd_pow h_q_dvd_pow
    have h_qℓ := (Nat.prime_dvd_prime_iff_eq h_qp h_l_mem.2).mp h_q_dvd_ℓ
    omega

/--
[factorization_le_log_of_pos](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
@[path]
private lemma factorization_le_log_of_pos
  [NeZero (n : ℕ)]
  {p : ℕ}
-- given
  (h_p : p > 1) :
-- imply
  n.factorization p ≤ Nat.log p n :=
-- proof
  Nat.le_log_of_pow_le h_p (le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne n)) (Nat.ordProj_dvd n p))

/--
[prime_pow_dvd_ecmSmoothScalar](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
@[path]
private lemma prime_pow_dvd_ecmSmoothScalar
  {B M p : ℕ}
-- given
  (h_p : Nat.Prime p)
  (h_pB : p < B) :
-- imply
  p ^ ecmSmoothExponent p M ∣ ecmSmoothScalar B M :=
-- proof
  Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h_pB, h_p⟩)

/--
[smooth_dvd_ecmSmoothScalar](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
@[path]
private lemma smooth_dvd_ecmSmoothScalar
  {n B M : ℕ}
-- given
  (h_n : n ≠ 0)
  (h_smooth : n ∈ Nat.smoothNumbers B)
  (h_bound : n ≤ (Nat.sqrt M + 1)²) :
-- imply
  n ∣ ecmSmoothScalar B M := by
-- proof
  rw [Nat.mem_smoothNumbers] at h_smooth
  rw [← Nat.factorization_le_iff_dvd h_n (ecmSmoothScalar_pos (B := B) (M := M)).ne']
  intro p
  if h_p : Nat.Prime p then
    if hfp : n.factorization p = 0 then
      simp [hfp]
    else
      have h_pn : p ∈ n.primeFactorsList := by
        rw [Nat.mem_primeFactorsList h_n]
        exact ⟨h_p, (h_p.dvd_iff_one_le_factorization h_n).mpr (Nat.pos_of_ne_zero hfp)⟩
      have h_pB : p < B := h_smooth.2 p h_pn
      have hdvd := prime_pow_dvd_ecmSmoothScalar (M := M) h_p h_pB
      have h_fact := (h_p.pow_dvd_iff_le_factorization (ecmSmoothScalar_pos (B := B) (M := M)).ne').mp hdvd
      calc
        _ ≤ Nat.log p n := @factorization_le_log_of_pos n ⟨h_n⟩ p h_p.one_lt
        _ ≤ Nat.log p ((Nat.sqrt M + 1)²) := Nat.log_mono_right h_bound
        _ ≤ (ecmSmoothScalar B M).factorization p := by
          simp only [ecmSmoothExponent] at h_fact; omega
  else
    simp [h_p]

/--
[ecm_algebraic_step](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
@[path]
private lemma ecm_algebraic_step
  {p₁ p₂ : ℕ} [Fact (Nat.Prime p₁)] [Fact (Nat.Prime p₂)]
  {c_cfg : ECMConfig}
  {p_params : ECMCurveParams}
  {P₁ : (p_params.curveModP p₁).Point}
  {P₂ : (p_params.curveModP p₂).Point}
-- given
  (h_p₁M : p₁ ≤ c_cfg.M)
  (h_smooth₁ : addOrderOf P₁ ∈ Nat.smoothNumbers c_cfg.B)
  (h_ord1_bound : addOrderOf P₁ ≤ (Nat.sqrt p₁ + 1)²)
  (h_notsmooth₂ : addOrderOf P₂ ∉ Nat.smoothNumbers c_cfg.B) :
-- imply
  ecmSmoothScalar c_cfg.B c_cfg.M • P₁ = 0 ∧ ecmSmoothScalar c_cfg.B c_cfg.M • P₂ ≠ 0 := by
-- proof
  constructor
  ·
    apply addOrderOf_dvd_iff_nsmul_eq_zero.mp
    apply smooth_dvd_ecmSmoothScalar (Nat.mem_smoothNumbers.mp h_smooth₁).1 h_smooth₁
    calc
      _ ≤ (Nat.sqrt p₁ + 1)² := h_ord1_bound
      _ ≤ (Nat.sqrt c_cfg.M + 1)² := by
        apply Nat.pow_le_pow_left
        exact Nat.add_le_add_right (Nat.sqrt_le_sqrt h_p₁M) 1
  ·
    intro h
    apply h_notsmooth₂
    exact Nat.mem_smoothNumbers_of_dvd (ecmSmoothScalar_smooth (B := c_cfg.B) (M := c_cfg.M))
      (addOrderOf_dvd_of_nsmul_eq_zero h)

/--
[ne_add_two_zero_of_sq_ne_four](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
@[path]
private lemma ne_add_two_zero_of_sq_ne_four
  [Field k]
  {A : k}
-- given
  (h : A² ≠ 4) :
-- imply
  A + 2 ≠ 0 := by
-- proof
  intro h_eq
  apply h
  apply sub_eq_zero.mp
  rw [show A² - 4 = (A + 2) * (A - 2) by ring, h_eq, zero_mul]

/--
[ne_sub_two_zero_of_sq_ne_four](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
@[path]
private lemma ne_sub_two_zero_of_sq_ne_four
  [Field k]
  {A : k}
-- given
  (h : A² ≠ 4) :
-- imply
  A - 2 ≠ 0 := by
-- proof
  intro h_eq
  apply h
  apply sub_eq_zero.mp
  rw [show A² - 4 = (A + 2) * (A - 2) by ring, h_eq, mul_zero]

/--
[not_isSquare_disc_of_no_roots](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
@[path]
private lemma not_isSquare_disc_of_no_roots
  [Field k]
  {A : k}
-- given
  (h_2 : (2 : k) ≠ 0)
  (h_no_root : ∀ r : k, r² + A * r + 1 ≠ 0) :
-- imply
  ¬ IsSquare (A² - 4) := by
-- proof
  intro ⟨d, hd⟩
  have hd' : d² = A² - 4 := by rw [sq]; linear_combination -hd
  have h4 : (4 : k) ≠ 0 := by
    intro h; apply h_2; have : (4 : k) = 2 * 2 := by ring
    rw [this] at h; exact (mul_eq_zero.mp h).elim id id
  have : ((-A + d) / 2)² + A * ((-A + d) / 2) + 1 = 0 := by
    suffices h : 4 * (((-A + d) / 2)² + A * ((-A + d) / 2) + 1) = 0 by
      exact (mul_eq_zero.mp h).resolve_left h4
    have key : 4 * (((-A + d) / 2)² + A * ((-A + d) / 2) + 1) =
      d² - A² + 4 := by field_simp; ring
    rw [key]; linear_combination hd'
  exact h_no_root _ this

/--
[isSquare_mul_or_of_not_isSquare_mul](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
@[path]
private lemma isSquare_mul_or_of_not_isSquare_mul
  [Field k]
  [Fintype k]
  [DecidableEq k]
  {a b c : k}
-- given
  (h_a : a ≠ 0)
  (h_b : b ≠ 0)
  (h_c : c ≠ 0)
  (h : ¬ IsSquare (a * b)) :
-- imply
  IsSquare (a * c) ∨ IsSquare (b * c) := by
-- proof
  have hχ_ab := quadraticChar_neg_one_iff_not_isSquare.mpr h
  rw [map_mul] at hχ_ab
  have hχa := quadraticChar_dichotomy (a := a) h_a
  have hχb := quadraticChar_dichotomy (a := b) h_b
  have hχc := quadraticChar_dichotomy (a := c) h_c
  obtain ha1 | ha1 := hχa
  ·
    obtain h_b1 | h_b1 := hχb
    ·
      rw [ha1, h_b1] at hχ_ab
      simp at hχ_ab
    ·
      obtain h_c1 | h_c1 := hχc
      ·
        left
        apply (quadraticChar_one_iff_isSquare (mul_ne_zero h_a h_c)).mp
        rw [map_mul, ha1, h_c1, mul_one]
      ·
        right
        apply (quadraticChar_one_iff_isSquare (mul_ne_zero h_b h_c)).mp
        rw [map_mul, h_b1, h_c1]
        ring
  ·
    obtain h_b1 | h_b1 := hχb
    ·
      obtain h_c1 | h_c1 := hχc
      ·
        right
        apply (quadraticChar_one_iff_isSquare (mul_ne_zero h_b h_c)).mp
        rw [map_mul, h_b1, h_c1, mul_one]
      ·
        left
        apply (quadraticChar_one_iff_isSquare (mul_ne_zero h_a h_c)).mp
        rw [map_mul, ha1, h_c1]
        ring
    ·
      rw [ha1, h_b1] at hχ_ab
      simp at hχ_ab

/--
[exists_By_sq_eq_of_isSquare_mul_inv](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
@[path]
private lemma exists_By_sq_eq_of_isSquare_mul_inv
  [Field k]
  {A B : k}
-- given
  (h_B : B ≠ 0)
  (h : IsSquare (A * B⁻¹)) :
-- imply
  ∃ y : k, B * y² = A := by
-- proof
  obtain ⟨t, ht⟩ := h
  refine ⟨t, ?_⟩
  have h1 : A = t * t * B := calc
    _ = A * B⁻¹ * B := by field_simp [h_B]
    _ = t * t * B := by rw [ht]
  calc
    _ = t * t * B := by rw [sq]; ring
    _ = A := h1.symm

/--
[montgomery_torsion_10_14](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
@[path]
private lemma montgomery_torsion_10_14
  [Field k]
  [Fintype k]
  [DecidableEq k]
  {A B : k}
-- given
  (h_2 : (2 : k) ≠ 0)
  (h_B : B ≠ 0)
  (h_A : A² ≠ 4) :
-- imply
  (∃ r s : k, r ≠ 0 ∧ s ≠ 0 ∧ r ≠ s ∧ r² + A * r + 1 = 0 ∧ s² + A * s + 1 = 0) ∨ (∃ y : k, B * y² = A + 2) ∨ (∃ y : k, B * y² = A - 2) := by
-- proof
  obtain ⟨r, h_r⟩ | h := Classical.em (∃ r : k, r² + A * r + 1 = 0)
  ·
    left
    refine ⟨r, -A - r, ?_, ?_, ?_, h_r, ?_⟩
    ·
      intro heq
      rw [heq] at h_r
      simp at h_r
    ·
      intro heq
      have : (-A - r)² + A * (-A - r) + 1 = 0 := by linear_combination h_r
      rw [heq] at this
      simp at this
    ·
      intro heq
      apply h_A
      have h_2r : 2 * r = -A := by linear_combination heq
      have h_A_eq : A = -(2 * r) := by linear_combination h_2r
      have h_r1 : r² = 1 := by
        have := h_r
        rw [h_A_eq] at this
        linear_combination -this
      calc
        _ = (-(2 * r))² := by rw [h_A_eq]
        _ = 4 * r² := by ring
        _ = 4 * 1 := by rw [h_r1]
        _ = 4 := by ring
    ·
      linear_combination h_r
  ·
    right
    push Not at h
    have hdisc : ¬ IsSquare (A² - 4) := not_isSquare_disc_of_no_roots h_2 h
    have h_factor : A² - 4 = (A + 2) * (A - 2) := by ring
    rw [h_factor] at hdisc
    have h_Ap2 : A + 2 ≠ 0 := ne_add_two_zero_of_sq_ne_four h_A
    have h_Am2 : A - 2 ≠ 0 := ne_sub_two_zero_of_sq_ne_four h_A
    have h_Binv : B⁻¹ ≠ 0 := inv_ne_zero h_B
    obtain hsq | hsq := isSquare_mul_or_of_not_isSquare_mul h_Ap2 h_Am2 h_Binv hdisc
    ·
      left
      exact exists_By_sq_eq_of_isSquare_mul_inv h_B hsq
    ·
      right
      exact exists_By_sq_eq_of_isSquare_mul_inv h_B hsq

/--
[isOrder2Point_of_root](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
@[path]
private lemma isOrder2Point_of_root
  [Field k]
  {A B r : k}
-- given
  (h_r : r² + A * r + 1 = 0)
  (h_r0 : r ≠ 0) :
-- imply
  IsOrder2Point A B r := by
-- proof
  refine ⟨?_, h_r0⟩
  unfold MontgomeryOnCurve
  have : r³ + A * r² + r = r * (r² + A * r + 1) := by ring
  rw [this, h_r, mul_zero]; ring

/--
[isOrder4Point_at_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
@[path]
private lemma isOrder4Point_at_one
  [Field k]
  {A B y : k}
-- given
  (h_y : B * y² = A + 2)
  (h_yNe : y ≠ 0) :
-- imply
  IsOrder4Point A B 1 y :=
-- proof
  ⟨by unfold MontgomeryOnCurve; linear_combination h_y, h_yNe, Or.inl rfl⟩

/--
[isOrder4Point_at_neg_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
@[path]
private lemma isOrder4Point_at_neg_one
  [Field k]
  {A B y : k}
-- given
  (h_y : B * y² = A - 2)
  (h_yNe : y ≠ 0) :
-- imply
  IsOrder4Point A B (-1) y :=
-- proof
  ⟨by unfold MontgomeryOnCurve; linear_combination h_y, h_yNe, Or.inr rfl⟩

/--
[y_ne_zero_of_By_sq_eq_add_two](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
@[path]
private lemma y_ne_zero_of_By_sq_eq_add_two
  [Field k]
  {A B y : k}
-- given
  (h_A : A² ≠ 4)
  (h_y : B * y² = A + 2) :
-- imply
  y ≠ 0 := by
-- proof
  intro heq; rw [heq, sq, mul_zero, mul_zero] at h_y; apply h_A
  have : A = -(2 : k) := by linear_combination h_y.symm
  rw [this]; ring

/--
[y_ne_zero_of_By_sq_eq_sub_two](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
@[path]
private lemma y_ne_zero_of_By_sq_eq_sub_two
  [Field k]
  {A B y : k}
-- given
  (h_A : A² ≠ 4)
  (h_y : B * y² = A - 2) :
-- imply
  y ≠ 0 := by
-- proof
  intro heq; rw [heq, sq, mul_zero, mul_zero] at h_y; apply h_A
  have : A = (2 : k) := by linear_combination h_y.symm
  rw [this]; ring

/--
[theorem_10_15_squareness](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
@[path]
private lemma theorem_10_15_squareness
  [Field k]
  {a b x₀ u v : k}
-- given
  (h_2 : (2 : k) ≠ 0)
  (h_curve_P : ShortWeierstrassOnCurve a b u v)
  (h_curve_2P : ShortWeierstrassOnCurve a b x₀ 0)
  (h_v : v ≠ 0)
  (h_double : x₀ = ((3 * u² + a) / (2 * v))² - 2 * u) :
-- imply
  (u - x₀)² = 3 * x₀² + a ∧ (3 * x₀² + a ≠ 0) := by
-- proof
  have h_b : b = -x₀³ - a * x₀ := by
    unfold ShortWeierstrassOnCurve at h_curve_2P; simp at h_curve_2P
    linear_combination -h_curve_2P
  have h_v2 : v² = u³ + a * u + (-x₀³ - a * x₀) := by
    simpa [ShortWeierstrassOnCurve, h_b] using h_curve_P
  have h_2v : (2 * v) ≠ 0 := mul_ne_zero h_2 h_v
  have hdbl_clear : (x₀ + 2 * u) * (2 * v)² = (3 * u² + a)² := by
    have h1 : x₀ + 2 * u = ((3 * u² + a) / (2 * v))² := by
      linear_combination h_double
    rw [h1, div_pow]
    field_simp [h_2v]
  have h_denom : 4 * (x₀ + 2 * u) * (u³ + a * u - x₀³ - a * x₀) =
      (3 * u² + a)² := calc
    _ = (x₀ + 2 * u) * (4 * (u³ + a * u - x₀³ - a * x₀)) := by ring
    _ = (x₀ + 2 * u) * (4 * v²) := by rw [h_v2]; ring
    _ = (x₀ + 2 * u) * (2 * v)² := by ring
    _ = (3 * u² + a)² := hdbl_clear
  have hsq_eq : ((u - x₀)² - (3 * x₀² + a))² = 0 := by
    linear_combination -h_denom
  have huz : (u - x₀)² = 3 * x₀² + a := by
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hsq_eq
    linear_combination this
  refine ⟨huz, ?_⟩
  intro h0
  have hu_eq : u = x₀ := by
    rw [h0] at huz
    exact sub_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp huz)
  have : v² = 0 := by
    rw [hu_eq] at h_v2
    linear_combination h_v2
  exact h_v (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this)

/--
[theorem_10_15_isomorphism](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
@[path]
private lemma theorem_10_15_isomorphism
  [Field k]
  {a b x₀ A B : k}
-- given
  (h_curve_2P : ShortWeierstrassOnCurve a b x₀ 0)
  (h_B_sq : B² * (3 * x₀² + a) = 1)
  (h_A : A = 3 * x₀ * B) :
-- imply
  ∀ x y : k, ShortWeierstrassOnCurve a b x y → MontgomeryOnCurve A B (B * (x - x₀)) (B * y) := by
-- proof
  intro x y h_xy
  unfold MontgomeryOnCurve
  rw [h_A]
  have h_b : b = -x₀³ - a * x₀ := by
    unfold ShortWeierstrassOnCurve at h_curve_2P; simp at h_curve_2P
    linear_combination -h_curve_2P
  unfold ShortWeierstrassOnCurve at h_xy
  rw [h_b] at h_xy
  have hstep : B² * y² =
    B² * (x³ - 3 * x₀² * x + 2 * x₀³) + (x - x₀) := by
    have h_poly : x³ + a * x + (-x₀³ - a * x₀) =
      x³ - 3 * x₀² * x + 2 * x₀³ + (3 * x₀² + a) * (x - x₀) := by ring
    calc
      _ = B² * (x³ + a * x + (-x₀³ - a * x₀)) := by rw [h_xy]
      _ = B² * (x³ - 3 * x₀² * x + 2 * x₀³ + (3 * x₀² + a) * (x - x₀)) := by
        rw [h_poly]
      _ = B² * (x³ - 3 * x₀² * x + 2 * x₀³) + B² * ((3 * x₀² + a) * (x - x₀)) := by ring
      _ = B² * (x³ - 3 * x₀² * x + 2 * x₀³) + (x - x₀) := by
        congr 1
        have hfac : B² * ((3 * x₀² + a) * (x - x₀)) =
            B² * (3 * x₀² + a) * (x - x₀) := by ring
        rw [hfac, h_B_sq, one_mul]
  calc
    _ = B * (B² * y²) := by ring
    _ = B * (B² * (x³ - 3 * x₀² * x + 2 * x₀³) + (x - x₀)) := by rw [hstep]
    _ = (B * (x - x₀))³ + 3 * x₀ * B * (B * (x - x₀))² + B * (x - x₀) := by ring

/--
[theorem_10_15_inverse](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
@[path]
private lemma theorem_10_15_inverse
  [Field k]
  {a b x₀ A B : k}
-- given
  (h_curve_2P : ShortWeierstrassOnCurve a b x₀ 0)
  (h_B_sq : B² * (3 * x₀² + a) = 1)
  (h_A : A = 3 * x₀ * B) :
-- imply
  ∀ X Y : k, MontgomeryOnCurve A B X Y → ShortWeierstrassOnCurve a b (X / B + x₀) (Y / B) := by
-- proof
  have h_B : B ≠ 0 := by intro h_B0; rw [h_B0] at h_B_sq; simp at h_B_sq
  have h_b : b = -x₀³ - a * x₀ := by
    unfold ShortWeierstrassOnCurve at h_curve_2P; simp at h_curve_2P
    linear_combination -h_curve_2P
  intro X Y hXY
  unfold MontgomeryOnCurve at hXY
  unfold ShortWeierstrassOnCurve
  rw [h_b, h_A] at *
  field_simp
  linear_combination hXY - X * h_B_sq

/--
[theorem_10_15_round_trip](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
@[path]
private lemma theorem_10_15_round_trip
  [Field k]
  {x₀ B : k}
-- given
  (h_B : B ≠ 0) :
-- imply
  (∀ x y : k, B * (x - x₀) / B + x₀ = x ∧ B * y / B = y) ∧ (∀ X Y : k, B * (X / B + x₀ - x₀) = X ∧ B * (Y / B) = Y) := by
-- proof
  constructor
  ·
    intro x y
    constructor
    ·
      field_simp [h_B]
      ring
    · field_simp [h_B]
  ·
    intro X Y
    constructor
    ·
      field_simp [h_B]
      ring
    · field_simp [h_B]

/--
[theorem_10_15](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
@[path]
private lemma main
  [Field k]
  {a b x₀ u v : k}
-- given
  (h_2 : (2 : k) ≠ 0)
  (h_curve_P : ShortWeierstrassOnCurve a b u v)
  (h_curve_2P : ShortWeierstrassOnCurve a b x₀ 0)
  (h_v : v ≠ 0)
  (h_double : x₀ = ((3 * u² + a) / (2 * v))² - 2 * u) :
-- imply
  ((u - x₀)² = 3 * x₀² + a ∧ (3 * x₀² + a ≠ 0)) ∧ (∀ B A : k, B² * (3 * x₀² + a) = 1 → A = 3 * x₀ * B → (∀ x y : k, ShortWeierstrassOnCurve a b x y → MontgomeryOnCurve A B (B * (x - x₀) : k) (B * y : k)) ∧ (∀ X Y : k, MontgomeryOnCurve A B X Y → ShortWeierstrassOnCurve a b (X / B + x₀ : k) (Y / B : k)) ∧ (∀ x y : k, B * (x - x₀) / B + x₀ = x ∧ B * y / B = y) ∧ (∀ X Y : k, B * (X / B + x₀ - x₀) = X ∧ B * (Y / B) = Y)) := by
-- proof
  refine ⟨theorem_10_15_squareness h_2 h_curve_P h_curve_2P h_v h_double,
    fun B A h_B h_A => ?_⟩
  have h_Bne : B ≠ 0 := by intro h0; rw [h0] at h_B; simp at h_B
  exact ⟨theorem_10_15_isomorphism h_curve_2P h_B h_A,
    theorem_10_15_inverse h_curve_2P h_B h_A,
    (theorem_10_15_round_trip h_Bne).1,
    (theorem_10_15_round_trip h_Bne).2⟩

/--
[shortWeierstrass_](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
@[path]
private lemma shortWeierstrass_eq_path
  [CommRing R]
  {a b : R} :
-- imply
  (shortWeierstrass a b).Δ = -16 * ecmDiscriminant a b :=
-- proof
  shortWeierstrass_Δ a b


/--
[isSmooth_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
public abbrev isSmooth_iff
  {B n : ℕ} :
-- imply
  IsSmooth B n ↔ n ≠ 0 ∧ ∀ p ∈ n.primeFactorsList, p ≤ B :=
-- proof
  _root_.isSmooth_iff_path

/--
[mem_factorBase_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
public abbrev mem_factorBase_iff
  {q B : ℕ} :
-- imply
  q ∈ factorBase B ↔ q ≤ B ∧ q.Prime :=
-- proof
  _root_.mem_factorBase_iff_path

/--
[dlog_mul](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
public abbrev dlog_mul
  {G : Type*} [CommGroup G]
  {g : G}
-- given
  (h_g : ∀ x : G, x ∈ Subgroup.zpowers g)
  {n : ℕ}
  (h_n : Nat.card G = n)
  {x y : G} :
-- imply
  dlog h_g h_n (x * y) = dlog h_g h_n x + dlog h_g h_n y :=
-- proof
  _root_.dlog_mul_path (h_g := h_g) (h_n := h_n)

/--
[dlog_inv](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
public abbrev dlog_inv
  {G : Type*} [CommGroup G]
  {g : G}
-- given
  (h_g : ∀ x : G, x ∈ Subgroup.zpowers g)
  {n : ℕ}
  (h_n : Nat.card G = n)
  {x : G} :
-- imply
  dlog h_g h_n x⁻¹ = -dlog h_g h_n x :=
-- proof
  _root_.dlog_inv_path (h_g := h_g) (h_n := h_n)

/--
[dlog_zpow_g](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
public abbrev dlog_zpow_g
  {G : Type*} [CommGroup G]
  {g : G}
-- given
  (h_g : ∀ x : G, x ∈ Subgroup.zpowers g)
  {n : ℕ}
  (h_n : Nat.card G = n)
  {i : ℤ} :
-- imply
  dlog h_g h_n (g ^ i) = (i : ZMod n) :=
-- proof
  _root_.dlog_zpow_g_path (h_g := h_g) (h_n := h_n)

/--
[dlog_zpow](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
public abbrev dlog_zpow
  {G : Type*} [CommGroup G]
  {g : G}
-- given
  (h_g : ∀ x : G, x ∈ Subgroup.zpowers g)
  {n : ℕ}
  (h_n : Nat.card G = n)
  {x : G}
  {k : ℤ} :
-- imply
  dlog h_g h_n (x ^ k) = (k : ZMod n) * dlog h_g h_n x :=
-- proof
  _root_.dlog_zpow_path (h_g := h_g) (h_n := h_n)

/--
[dlog_prod](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
public abbrev dlog_prod
  {G : Type*} [CommGroup G]
  {g : G}
-- given
  (h_g : ∀ x : G, x ∈ Subgroup.zpowers g)
  {n : ℕ}
  (h_n : Nat.card G = n)
  {S : Finset ℕ}
  {f : ℕ → G} :
-- imply
  dlog h_g h_n (∏ q ∈ S, f q) = ∑ q ∈ S, dlog h_g h_n (f q) :=
-- proof
  _root_.dlog_prod_path (h_g := h_g) (h_n := h_n)

/--
[dlog_generator](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
public abbrev dlog_generator
  {G : Type*} [CommGroup G]
  {g : G}
-- given
  (h_g : ∀ x : G, x ∈ Subgroup.zpowers g)
  {n : ℕ}
  (h_n : Nat.card G = n) :
-- imply
  dlog h_g h_n g = (1 : ZMod n) :=
-- proof
  _root_.dlog_generator_path (h_g := h_g) (h_n := h_n)

/--
[dlog_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
public abbrev dlog_one
  {G : Type*} [CommGroup G]
  {g : G}
-- given
  (h_g : ∀ x : G, x ∈ Subgroup.zpowers g)
  {n : ℕ}
  (h_n : Nat.card G = n) :
-- imply
  dlog h_g h_n (1 : G) = (0 : ZMod n) :=
-- proof
  _root_.dlog_one_path (h_g := h_g) (h_n := h_n)

/--
[index_calculus_relation](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
public abbrev index_calculus_relation
  [CommGroup G]
  {g : G}
  {n : ℕ}
  {S : Finset ℕ}
  {f : ℕ → G}
  {e_exps : ℕ → ℤ}
  {b : G}
  {e : ℤ}
-- given
  (h_g : ∀ x : G, x ∈ Subgroup.zpowers g)
  (h_n : Nat.card G = n)
  (h_fact : g ^ e * b⁻¹ = ∏ q ∈ S, f q ^ e_exps q) :
-- imply
  (∑ q ∈ S, (e_exps q : ZMod n) * dlog h_g h_n (f q)) + dlog h_g h_n b = (e : ZMod n) :=
-- proof
  _root_.index_calculus_relation_path (h_g := h_g) (h_n := h_n) (h_fact := h_fact)

/--
[le_foldl_max_init](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
public abbrev PollardPM1.le_foldl_max_init
  {l : List ℕ}
  {i_init : ℕ} :
-- imply
  i_init ≤ l.foldl max i_init :=
-- proof
  _root_.le_foldl_max_init

/--
[le_foldl_max_of_mem_list](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
public abbrev PollardPM1.le_foldl_max_of_mem_list
  {l : List ℕ}
  {x : ℕ}
  {i_init : ℕ}
-- given
  (h_x : x ∈ l) :
-- imply
  x ≤ l.foldl max i_init :=
-- proof
  _root_.le_foldl_max_of_mem_list (h_x := h_x)

/--
[isBSmooth_largestPrimeFactor](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
public abbrev PollardPM1.isBSmooth_largestPrimeFactor
  {n : ℕ}
-- given
  (h_n : n ≠ 0) :
-- imply
  IsBSmooth (largestPrimeFactor n) n :=
-- proof
  _root_.isBSmooth_largestPrimeFactor (h_n := h_n)

/--
[foldl_max_le_of_init_and_elems](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
public abbrev PollardPM1.foldl_max_le_of_init_and_elems
  {l : List ℕ}
  {i_init B : ℕ}
-- given
  (h_init : i_init ≤ B)
  (h : ∀ x ∈ l, x ≤ B) :
-- imply
  l.foldl max i_init ≤ B :=
-- proof
  _root_.foldl_max_le_of_init_and_elems (h_init := h_init) (h := h)

/--
[factorization_le_clog](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
public abbrev PollardPM1.factorization_le_clog
  {q n N : ℕ}
-- given
  (h_q : q > 1)
  (h_n : n ≠ 0)
  (h_nN : n < N) :
-- imply
  n.factorization q ≤ Nat.clog q N :=
-- proof
  _root_.factorization_le_clog (h_q := h_q) (h_n := h_n) (h_nN := h_nN)

/--
[smoothExponent_pos](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
public abbrev PollardPM1.smoothExponent_pos
  {N B : ℕ} :
-- imply
  0 < smoothExponent N B :=
-- proof
  _root_.smoothExponent_pos

/--
[prime_not_dvd_smoothExponent](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
public abbrev PollardPM1.prime_not_dvd_smoothExponent
  {q N B : ℕ}
-- given
  (h_q : Nat.Prime q)
  (h_qB : B < q) :
-- imply
  ¬(q ∣ smoothExponent N B) :=
-- proof
  _root_.prime_not_dvd_smoothExponent (h_q := h_q) (h_qB := h_qB)

/--
[dvd_smoothExponent_of_isBSmooth](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
public abbrev PollardPM1.dvd_smoothExponent_of_isBSmooth
  {n N B : ℕ}
-- given
  (h_smooth : IsBSmooth B n)
  (h_nN : n < N) :
-- imply
  n ∣ smoothExponent N B :=
-- proof
  _root_.dvd_smoothExponent_of_isBSmooth (h_smooth := h_smooth) (h_nN := h_nN)

/--
[pow_smoothExponent_eq_one_mod](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
public abbrev PollardPM1.pow_smoothExponent_eq_one_mod
  {p N B : ℕ}
  {u : (ZMod p)ˣ}
-- given
  (h_p : Nat.Prime p)
  (h_smooth : IsBSmooth B (p - 1))
  (h_nN : p - 1 < N) :
-- imply
  (u : ZMod p) ^ smoothExponent N B = 1 :=
-- proof
  _root_.pow_smoothExponent_eq_one_mod (h_p := h_p) (h_smooth := h_smooth) (h_nN := h_nN)

/--
[gcd_proper_divisor](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
public abbrev PollardPM1.gcd_proper_divisor
  {n N p q : ℕ}
-- given
  (h_pN : p ∣ N)
  (h_qN : q ∣ N)
  (h_p : Nat.Prime p)
  (h_pn : p ∣ n)
  (h_qn : ¬(q ∣ n))
  (h_N : N > 1) :
-- imply
  1 < Nat.gcd n N ∧ Nat.gcd n N < N :=
-- proof
  _root_.gcd_proper_divisor (h_pN := h_pN) (h_qN := h_qN) (h_p := h_p) (h_pn := h_pn) (h_qn := h_qn) (h_N := h_N)

/--
[smoothExponent_dvd_of_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
public abbrev PollardPM1.smoothExponent_dvd_of_le
  {N B₁ B₂ : ℕ}
-- given
  (h : B₁ ≤ B₂) :
-- imply
  smoothExponent N B₁ ∣ smoothExponent N B₂ :=
-- proof
  _root_.smoothExponent_dvd_of_le (h := h)

/--
[list_foldl_max_mem_or_eq_init](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
public abbrev PollardPM1.list_foldl_max_mem_or_eq_init :
-- imply
  ∀ (l : List ℕ) (i_init : ℕ), l.foldl max i_init ∈ l ∨ l.foldl max i_init = i_init :=
-- proof
  _root_.list_foldl_max_mem_or_eq_init

/--
[largestPrimeFactor_mem_primeFactorsList](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
public abbrev PollardPM1.largestPrimeFactor_mem_primeFactorsList
  {n : ℕ}
-- given
  (h : Nat.Prime (largestPrimeFactor n)) :
-- imply
  largestPrimeFactor n ∈ n.primeFactorsList :=
-- proof
  _root_.largestPrimeFactor_mem_primeFactorsList (h := h)

/--
[largestPrimeFactor_dvd](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
public abbrev PollardPM1.largestPrimeFactor_dvd
  {n : ℕ}
-- given
  (h : Nat.Prime (largestPrimeFactor n))
  (h_n : n ≠ 0) :
-- imply
  largestPrimeFactor n ∣ n :=
-- proof
  _root_.largestPrimeFactor_dvd (h := h) (h_n := h_n)

/--
[card_mth_roots_mul_largest_prime_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
public abbrev PollardPM1.card_mth_roots_mul_largest_prime_le
  {q m : ℕ}
-- given
  (h_q : Nat.Prime q)
  (h_lq_prime : Nat.Prime (largestPrimeFactor (q - 1)))
  (h_lq_not_dvd : ¬(largestPrimeFactor (q - 1) ∣ m)) :
-- imply
  Nat.card ↥(powMonoidHom (α := (ZMod q)ˣ) m).ker * largestPrimeFactor (q - 1) ≤ q - 1 :=
-- proof
  _root_.card_mth_roots_mul_largest_prime_le (h_q := h_q) (h_lq_prime := h_lq_prime) (h_lq_not_dvd := h_lq_not_dvd)

/--
[largestPrimeFactor_prime_of_pos](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
public abbrev PollardPM1.largestPrimeFactor_prime_of_pos
  {n : ℕ}
-- given
  (h : largestPrimeFactor n > 0) :
-- imply
  Nat.Prime (largestPrimeFactor n) :=
-- proof
  _root_.largestPrimeFactor_prime_of_pos (h := h)

/--
[shortWeierstrass_Δ](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)

`-16 (4 a³ + 27 b²) = -16 · ecmDiscriminant a b`.
-/
public abbrev ECMFactoring.shortWeierstrass_Δ
  {R : Type*} [CommRing R]
-- given
  (a b : R) :
-- imply
  (shortWeierstrass a b).Δ = -16 * ecmDiscriminant a b :=
-- proof
  _root_.shortWeierstrass_Δ (a := a) (b := b)

/--
[ECMCurveParams.point_on_curve](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
public abbrev ECMFactoring.ECMCurveParams.point_on_curve
  {p_params : ECMCurveParams} :
-- imply
  WeierstrassCurve.Affine.Equation p_params.curve p_params.x₀ p_params.y₀ :=
-- proof
  _root_.point_on_curve_path

/--
[ecmSmoothExponent_bound_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
public abbrev ECMFactoring.ecmSmoothExponent_bound_le
  {ℓ M : ℕ}
-- given
  (h_l : ℓ > 1) :
-- imply
  ℓ ^ (ecmSmoothExponent ℓ M - 1) ≤ (Nat.sqrt M + 1)² :=
-- proof
  _root_.ecmSmoothExponent_bound_le h_l

/--
[ecmSmoothExponent_bound_lt](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
public abbrev ECMFactoring.ecmSmoothExponent_bound_lt
  {ℓ M : ℕ}
-- given
  (h_l : ℓ > 1) :
-- imply
  (Nat.sqrt M + 1)² < ℓ ^ ecmSmoothExponent ℓ M :=
-- proof
  _root_.ecmSmoothExponent_bound_lt (h_l := h_l)

/--
[ecmSmoothScalar_pos](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
public abbrev ECMFactoring.ecmSmoothScalar_pos
  {B M : ℕ} :
-- imply
  0 < ecmSmoothScalar B M :=
-- proof
  _root_.ecmSmoothScalar_pos

/--
[ecmSmoothScalar_smooth](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
public abbrev ECMFactoring.ecmSmoothScalar_smooth
  {B M : ℕ} :
-- imply
  ecmSmoothScalar B M ∈ Nat.smoothNumbers B :=
-- proof
  _root_.ecmSmoothScalar_smooth

/--
[factorization_le_log_of_pos](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
public abbrev ECMFactoring.factorization_le_log_of_pos
  {n p : ℕ}
-- given
  (h_n : n > 0)
  (h_p : p > 1) :
-- imply
  n.factorization p ≤ Nat.log p n :=
-- proof
  @_root_.factorization_le_log_of_pos n ⟨Nat.ne_of_gt h_n⟩ p h_p

/--
[prime_pow_dvd_ecmSmoothScalar](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
public abbrev ECMFactoring.prime_pow_dvd_ecmSmoothScalar
  {B M p : ℕ}
-- given
  (h_p : Nat.Prime p)
  (h_pB : p < B) :
-- imply
  p ^ ecmSmoothExponent p M ∣ ecmSmoothScalar B M :=
-- proof
  _root_.prime_pow_dvd_ecmSmoothScalar (h_p := h_p) (h_pB := h_pB)

/--
[smooth_dvd_ecmSmoothScalar](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
public abbrev ECMFactoring.smooth_dvd_ecmSmoothScalar
  {n B M : ℕ}
-- given
  (h_n : n ≠ 0)
  (h_smooth : n ∈ Nat.smoothNumbers B)
  (h_bound : n ≤ (Nat.sqrt M + 1)²) :
-- imply
  n ∣ ecmSmoothScalar B M :=
-- proof
  _root_.smooth_dvd_ecmSmoothScalar (h_n := h_n) (h_smooth := h_smooth) (h_bound := h_bound)

/--
[ecm_algebraic_step](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
public abbrev ECMFactoring.ecm_algebraic_step
  {c_cfg : ECMConfig}
  {p_params : ECMCurveParams}
  {p₁ p₂ : ℕ}
  [Fact (Nat.Prime p₁)]
  [Fact (Nat.Prime p₂)]
  {P₁ : (p_params.curveModP p₁).Point}
  {P₂ : (p_params.curveModP p₂).Point}
-- given
  (h_p₁M : p₁ ≤ c_cfg.M)
  (h_smooth₁ : addOrderOf P₁ ∈ Nat.smoothNumbers c_cfg.B)
  (h_ord1_bound : addOrderOf P₁ ≤ (Nat.sqrt p₁ + 1)²)
  (h_notsmooth₂ : addOrderOf P₂ ∉ Nat.smoothNumbers c_cfg.B) :
-- imply
  ecmSmoothScalar c_cfg.B c_cfg.M • P₁ = 0 ∧ ecmSmoothScalar c_cfg.B c_cfg.M • P₂ ≠ 0 :=
-- proof
  _root_.ecm_algebraic_step (h_p₁M := h_p₁M) (h_smooth₁ := h_smooth₁) (h_ord1_bound := h_ord1_bound) (h_notsmooth₂ := h_notsmooth₂)

/--
[ne_add_two_zero_of_sq_ne_four](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
public abbrev MontgomeryTorsion.ne_add_two_zero_of_sq_ne_four
  [Field k]
  {A : k}
-- given
  (h : A² ≠ 4) :
-- imply
  A + 2 ≠ 0 :=
-- proof
  _root_.ne_add_two_zero_of_sq_ne_four (h := h)

/--
[ne_sub_two_zero_of_sq_ne_four](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
public abbrev MontgomeryTorsion.ne_sub_two_zero_of_sq_ne_four
  [Field k]
  {A : k}
-- given
  (h : A² ≠ 4) :
-- imply
  A - 2 ≠ 0 :=
-- proof
  _root_.ne_sub_two_zero_of_sq_ne_four (h := h)

/--
[not_isSquare_disc_of_no_roots](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
public abbrev MontgomeryTorsion.not_isSquare_disc_of_no_roots
  [Field k]
  {A : k}
-- given
  (h_2 : (2 : k) ≠ 0)
  (h_no_root : ∀ r : k, r² + A * r + 1 ≠ 0) :
-- imply
  ¬ IsSquare (A² - 4) :=
-- proof
  _root_.not_isSquare_disc_of_no_roots (h_2 := h_2) (h_no_root := h_no_root)

/--
[isSquare_mul_or_of_not_isSquare_mul](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
public abbrev MontgomeryTorsion.isSquare_mul_or_of_not_isSquare_mul
  [Field k]
  [Fintype k]
  [DecidableEq k]
  {a b c : k}
-- given
  (h_a : a ≠ 0)
  (h_b : b ≠ 0)
  (h_c : c ≠ 0)
  (h : ¬ IsSquare (a * b)) :
-- imply
  IsSquare (a * c) ∨ IsSquare (b * c) :=
-- proof
  _root_.isSquare_mul_or_of_not_isSquare_mul (h_a := h_a) (h_b := h_b) (h_c := h_c) (h := h)

/--
[exists_By_sq_eq_of_isSquare_mul_inv](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
public abbrev MontgomeryTorsion.exists_By_sq_eq_of_isSquare_mul_inv
  [Field k]
  {A B : k}
-- given
  (h_B : B ≠ 0)
  (h : IsSquare (A * B⁻¹)) :
-- imply
  ∃ y : k, B * y² = A :=
-- proof
  _root_.exists_By_sq_eq_of_isSquare_mul_inv (h_B := h_B) (h := h)

/--
[montgomery_torsion_10_14](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
public abbrev MontgomeryTorsion.montgomery_torsion_10_14
  [Field k]
  [Fintype k]
  [DecidableEq k]
  {A B : k}
-- given
  (h_2 : (2 : k) ≠ 0)
  (h_B : B ≠ 0)
  (h_A : A² ≠ 4) :
-- imply
  (∃ r s : k, r ≠ 0 ∧ s ≠ 0 ∧ r ≠ s ∧ r² + A * r + 1 = 0 ∧ s² + A * s + 1 = 0) ∨ (∃ y : k, B * y² = A + 2) ∨ (∃ y : k, B * y² = A - 2) :=
-- proof
  _root_.montgomery_torsion_10_14 (h_2 := h_2) (h_B := h_B) (h_A := h_A)

/--
[isOrder2Point_of_root](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
public abbrev MontgomeryTorsion.isOrder2Point_of_root
  [Field k]
  {A B r : k}
-- given
  (h_r : r² + A * r + 1 = 0)
  (h_r0 : r ≠ 0) :
-- imply
  IsOrder2Point A B r :=
-- proof
  _root_.isOrder2Point_of_root (h_r := h_r) (h_r0 := h_r0)

/--
[isOrder4Point_at_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
public abbrev MontgomeryTorsion.isOrder4Point_at_one
  [Field k]
  {A B y : k}
-- given
  (h_y : B * y² = A + 2)
  (h_yNe : y ≠ 0) :
-- imply
  IsOrder4Point A B 1 y :=
-- proof
  _root_.isOrder4Point_at_one (h_y := h_y) (h_yNe := h_yNe)

/--
[isOrder4Point_at_neg_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
public abbrev MontgomeryTorsion.isOrder4Point_at_neg_one
  [Field k]
  {A B y : k}
-- given
  (h_y : B * y² = A - 2)
  (h_yNe : y ≠ 0) :
-- imply
  IsOrder4Point A B (-1) y :=
-- proof
  _root_.isOrder4Point_at_neg_one (h_y := h_y) (h_yNe := h_yNe)

/--
[y_ne_zero_of_By_sq_eq_add_two](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
public abbrev MontgomeryTorsion.y_ne_zero_of_By_sq_eq_add_two
  [Field k]
  {A B y : k}
-- given
  (h_A : A² ≠ 4)
  (h_y : B * y² = A + 2) :
-- imply
  y ≠ 0 :=
-- proof
  _root_.y_ne_zero_of_By_sq_eq_add_two (h_A := h_A) (h_y := h_y)

/--
[y_ne_zero_of_By_sq_eq_sub_two](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
public abbrev MontgomeryTorsion.y_ne_zero_of_By_sq_eq_sub_two
  [Field k]
  {A B y : k}
-- given
  (h_A : A² ≠ 4)
  (h_y : B * y² = A - 2) :
-- imply
  y ≠ 0 :=
-- proof
  _root_.y_ne_zero_of_By_sq_eq_sub_two (h_A := h_A) (h_y := h_y)

/--
[theorem_10_15_squareness](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
public abbrev MontgomeryTorsion.theorem_10_15_squareness
  [Field k]
  {a b x₀ u v : k}
-- given
  (h_2 : (2 : k) ≠ 0)
  (h_curve_P : ShortWeierstrassOnCurve a b u v)
  (h_curve_2P : ShortWeierstrassOnCurve a b x₀ 0)
  (h_v : v ≠ 0)
  (h_double : x₀ = ((3 * u² + a) / (2 * v))² - 2 * u) :
-- imply
  (u - x₀)² = 3 * x₀² + a ∧ (3 * x₀² + a ≠ 0) :=
-- proof
  _root_.theorem_10_15_squareness (h_2 := h_2) (h_curve_P := h_curve_P) (h_curve_2P := h_curve_2P) (h_v := h_v) (h_double := h_double)

/--
[theorem_10_15_isomorphism](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
public abbrev MontgomeryTorsion.theorem_10_15_isomorphism
  [Field k]
  {a b x₀ A B : k}
-- given
  (h_curve_2P : ShortWeierstrassOnCurve a b x₀ 0)
  (h_B_sq : B² * (3 * x₀² + a) = 1)
  (h_A : A = 3 * x₀ * B) :
-- imply
  ∀ x y : k, ShortWeierstrassOnCurve a b x y → MontgomeryOnCurve A B (B * (x - x₀)) (B * y) :=
-- proof
  _root_.theorem_10_15_isomorphism (h_curve_2P := h_curve_2P) (h_B_sq := h_B_sq) (h_A := h_A)

/--
[theorem_10_15_inverse](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
public abbrev MontgomeryTorsion.theorem_10_15_inverse
  [Field k]
  {a b x₀ A B : k}
-- given
  (h_curve_2P : ShortWeierstrassOnCurve a b x₀ 0)
  (h_B_sq : B² * (3 * x₀² + a) = 1)
  (h_A : A = 3 * x₀ * B) :
-- imply
  ∀ X Y : k, MontgomeryOnCurve A B X Y → ShortWeierstrassOnCurve a b (X / B + x₀) (Y / B) :=
-- proof
  _root_.theorem_10_15_inverse (h_curve_2P := h_curve_2P) (h_B_sq := h_B_sq) (h_A := h_A)

/--
[theorem_10_15_round_trip](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
public abbrev MontgomeryTorsion.theorem_10_15_round_trip
  [Field k]
  {x₀ B : k}
-- given
  (h_B : B ≠ 0) :
-- imply
  (∀ x y : k, B * (x - x₀) / B + x₀ = x ∧ B * y / B = y) ∧ (∀ X Y : k, B * (X / B + x₀ - x₀) = X ∧ B * (Y / B) = Y) :=
-- proof
  _root_.theorem_10_15_round_trip (h_B := h_B)

/--
[theorem_10_15](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
public abbrev MontgomeryTorsion.theorem_10_15
  [Field k]
  {a b x₀ u v : k}
-- given
  (h_2 : (2 : k) ≠ 0)
  (h_curve_P : ShortWeierstrassOnCurve a b u v)
  (h_curve_2P : ShortWeierstrassOnCurve a b x₀ 0)
  (h_v : v ≠ 0)
  (h_double : x₀ = ((3 * u² + a) / (2 * v))² - 2 * u) :
-- imply
  ((u - x₀)² = 3 * x₀² + a ∧ (3 * x₀² + a ≠ 0)) ∧ (∀ B A : k, B² * (3 * x₀² + a) = 1 → A = 3 * x₀ * B → (∀ x y : k, ShortWeierstrassOnCurve a b x y → MontgomeryOnCurve A B (B * (x - x₀) : k) (B * y : k)) ∧ (∀ X Y : k, MontgomeryOnCurve A B X Y → ShortWeierstrassOnCurve a b (X / B + x₀ : k) (Y / B : k)) ∧ (∀ x y : k, B * (x - x₀) / B + x₀ = x ∧ B * y / B = y) ∧ (∀ X Y : k, B * (X / B + x₀ - x₀) = X ∧ B * (Y / B) = Y)) :=
-- proof
  _root_.main (h_2 := h_2) (h_curve_P := h_curve_P) (h_curve_2P := h_curve_2P) (h_v := h_v) (h_double := h_double)

/--
[shortWeierstrass_](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/IntegerFactorization.lean)
-/
public abbrev shortWeierstrass__eq
  [CommRing R]
  {a b : R} :
-- imply
  (shortWeierstrass a b).Δ = -16 * ecmDiscriminant a b :=
-- proof
  _root_.shortWeierstrass_eq_path


-- created on 2026-10-23
-- updated on 2026-12-22
