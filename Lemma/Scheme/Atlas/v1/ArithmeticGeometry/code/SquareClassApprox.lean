module
public import Notation.Algebra.Power
public import Instance.GetElem.FunctionFin.Nat.Type.Fun_Lt
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.ArithmeticGeometry.code.SquareClassApprox
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open scoped BigOperators


/--
[PadicSameSquareClass.refl](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/SquareClassApprox.lean)
-/
@[path]
private lemma main
  {p : ℕ} [Fact (Nat.Prime p)]
  {a : ℚ_[p]} :
-- imply
  PadicSameSquareClass p a a :=
-- proof
  ⟨1, one_ne_zero, by ring⟩

/--
[PadicSameSquareClass.trans](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/SquareClassApprox.lean)
-/
@[path]
private lemma trans_path
  {p : ℕ} [Fact (Nat.Prime p)]
  {a b c : ℚ_[p]}
-- given
  (h_ab : PadicSameSquareClass p a b)
  (h_bc : PadicSameSquareClass p b c) :
-- imply
  PadicSameSquareClass p a c := by
-- proof
  obtain ⟨u, hu, h_bc_u⟩ := h_bc
  obtain ⟨v, hv, h_ab_v⟩ := h_ab
  exact ⟨u * v, mul_ne_zero hu hv, by rw [h_ab_v, h_bc_u]; ring⟩

/--
[square_class_mul_of_div](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/SquareClassApprox.lean)
-/
@[path]
private lemma square_class_mul_of_div_path
  {p : ℕ} [Fact (Nat.Prime p)]
  {r s : ℚ} {x : ℚ_[p]}
-- given
  (h_x : x ≠ 0)
  (h_s : (s : ℚ) ≠ 0)
  (h : PadicSameSquareClass p (↑r : ℚ_[p]) ((↑s : ℚ_[p]) * x⁻¹)) :
-- imply
  PadicSameSquareClass p (↑(r * s) : ℚ_[p]) x := by
-- proof
  obtain ⟨w, hw, hrw⟩ := h
  refine ⟨(↑s : ℚ_[p]) * x⁻¹ * w, ?_, ?_⟩
  · exact mul_ne_zero (mul_ne_zero (Rat.cast_ne_zero.mpr h_s) (inv_ne_zero h_x)) hw
  ·
    rw [show (↑(r * s) : ℚ_[p]) = (↑r : ℚ_[p]) * (↑s : ℚ_[p]) by push_cast; ring,
      hrw]
    field_simp

/--
[real_same_sign_same_square_class](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/SquareClassApprox.lean)
-/
@[path]
private lemma real_same_sign_same_square_class_path
  {a b : ℝ}
-- given
  (h_ab : 0 < a * b) :
-- imply
  RealSameSquareClass a b := by
-- proof
  have hab' : 0 < a / b := by
    rw [div_pos_iff]
    obtain ⟨ha', hb'⟩ | ⟨ha', hb'⟩ := mul_pos_iff.mp h_ab
    ·
      left
      exact ⟨ha', hb'⟩
    ·
      right
      exact ⟨ha', hb'⟩
  refine ⟨√(a / b), ?_, ?_⟩
  · exact ne_of_gt (Real.sqrt_pos.mpr hab')
  ·
    have hb0 : b ≠ 0 := right_ne_zero_of_mul (ne_of_gt h_ab)
    rw [Real.sq_sqrt hab'.le]
    field_simp

/--
[padicValRat_prime_zpow](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/SquareClassApprox.lean)
-/
@[path]
private lemma padicValRat_prime_zpow_path
  {p : ℕ} [Fact (Nat.Prime p)]
  {v : ℤ} :
-- imply
  padicValRat p ((p : ℚ) ^ v) = v := by
-- proof
  have hp0 : (p : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero
  obtain n | n := v
  ·
    simp only [Int.ofNat_eq_natCast, zpow_natCast]
    rw [padicValRat.pow]
    simp [padicValRat.of_nat]
  ·
    simp only [zpow_negSucc]
    rw [padicValRat.inv, padicValRat.pow]
    simp [padicValRat.of_nat]
    omega

/--
[padicNorm_prime_self_zpow](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/SquareClassApprox.lean)
-/
@[path]
private lemma padicNorm_prime_self_zpow_path
  {p : ℕ} [Fact (Nat.Prime p)]
  {v : ℤ} :
-- imply
  padicNorm p ((p : ℚ) ^ v) = (p : ℚ) ^ Neg.neg v := by
-- proof
  have hne : (p : ℚ) ^ v ≠ 0 :=
    zpow_ne_zero v (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero)
  rw [padicNorm.eq_zpow_of_nonzero hne, padicValRat_prime_zpow_path]

/--
[padicNorm_prime_zpow_ne](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/SquareClassApprox.lean)
-/
@[path]
private lemma padicNorm_prime_zpow_ne_path
  {p q : ℕ} [Fact (Nat.Prime p)] [Fact (Nat.Prime q)]
  {v : ℤ}
-- given
  (h_ne : p ≠ q) :
-- imply
  padicNorm q ((p : ℚ) ^ v) = 1 := by
-- proof
  have hne : (p : ℚ) ^ v ≠ 0 :=
    zpow_ne_zero v (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero)
  rw [padicNorm.eq_zpow_of_nonzero hne]
  suffices padicValRat q ((p : ℚ) ^ v) = 0 by rw [this, neg_zero, zpow_zero]
  have hval : padicValNat q p = 0 := by
    rw [padicValNat.eq_zero_iff]
    right
    right
    intro h
    apply h_ne
    exact ((Nat.prime_dvd_prime_iff_eq (Fact.out : Nat.Prime q) (Fact.out : Nat.Prime p)).mp h).symm
  obtain n | n := v
  ·
    simp only [Int.ofNat_eq_natCast, zpow_natCast]
    rw [padicValRat.pow]
    simp [padicValRat.of_nat, hval]
  ·
    simp only [zpow_negSucc]
    rw [padicValRat.inv, padicValRat.pow]
    simp [padicValRat.of_nat, hval]

/--
[padicNorm_prod_at_prime](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/SquareClassApprox.lean)
-/
@[path]
private lemma padicNorm_prod_at_prime_path
  {n : ℕ} {p : Fin n → ℕ} {v : Fin n → ℤ} {i : Fin n}
-- given
  (h_p : ∀ i : Fin n, Fact (p[i].Prime))
  (h_inj : p.Injective) :
-- imply
  padicNorm p[i] (∏ j : Fin n, (p[j] : ℚ) ^ v[j]) =
    padicNorm p[i] ((p[i] : ℚ) ^ v[i]) := by
-- proof
  have := h_p i
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  rw [padicNorm.mul]
  suffices h : ∏ x ∈ Finset.univ.erase i,
    padicNorm p[i] ((p[x] : ℚ) ^ v[x]) = 1 by
    have h_prod : padicNorm p[i]
      (∏ x ∈ Finset.univ.erase i, (p[x] : ℚ) ^ v[x]) =
      ∏ x ∈ Finset.univ.erase i,
        padicNorm p[i] ((p[x] : ℚ) ^ v[x]) := by
      let f : MonoidWithZeroHom ℚ ℚ :=
        { toFun := padicNorm p[i], map_zero' := padicNorm.zero,
          map_one' := padicNorm.one, map_mul' := padicNorm.mul }
      exact map_prod f _ _
    rw [h_prod, h, mul_one]
  apply Finset.prod_eq_one
  intro j hj
  have := h_p j
  exact padicNorm_prime_zpow_ne_path (p := p[j]) (q := p[i]) (v := v[j])
    (h_ne := fun h => (Finset.ne_of_mem_erase hj) (h_inj h))

/--
[padicNorm_prod_primes_eq_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/SquareClassApprox.lean)
-/
@[path]
private lemma padicNorm_prod_primes_eq_one_path
  {n q : ℕ} {p : Fin n → ℕ} {v : Fin n → ℤ} [Fact (Nat.Prime q)]
-- given
  (h_p : ∀ i : Fin n, Fact (p[i].Prime))
  (h_not : ∀ i : Fin n, q ≠ p[i]) :
-- imply
  padicNorm q (∏ i : Fin n, (p[i] : ℚ) ^ v[i]) = 1 := by
-- proof
  have h_prod : padicNorm q (∏ i : Fin n, (p[i] : ℚ) ^ v[i]) =
    ∏ i : Fin n, padicNorm q ((p[i] : ℚ) ^ v[i]) := by
    let f : MonoidWithZeroHom ℚ ℚ :=
      { toFun := padicNorm q, map_zero' := padicNorm.zero, map_one' := padicNorm.one,
        map_mul' := padicNorm.mul }
    exact map_prod f _ _
  rw [h_prod]
  apply Finset.prod_eq_one
  intro i _
  have := h_p i
  exact padicNorm_prime_zpow_ne_path (p := p[i]) (q := q) (v := v[i])
    (h_ne := (h_not i).symm)

/--
[padic_unit_square_class_of_congr](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/SquareClassApprox.lean)
-/
@[path]
private lemma padic_unit_square_class_of_congr_path
  {p e : ℕ} [Fact (Nat.Prime p)]
  {u v : ℤ_[p]}
-- given
  (h_u : IsUnit u)
  (h_v : IsUnit v)
  (h_e : e = if p = 2 then 3 else 1)
  (h_cong : PadicInt.toZModPow e u = PadicInt.toZModPow e v) :
-- imply
  PadicSameSquareClass p (u : ℚ_[p]) (v : ℚ_[p]) := by
-- proof
  let c : ℤ_[p] := u * ↑h_v.unit⁻¹
  have hc_unit : IsUnit c := h_u.mul ⟨h_v.unit⁻¹, rfl⟩
  have hc_norm : ‖c - 1‖ ≤ (↑p : ℝ) ^ (-e : ℤ) := by
    have hv_inv_norm : ‖(↑h_v.unit⁻¹ : ℤ_[p])‖ = 1 := by
      have : IsUnit (↑h_v.unit⁻¹ : ℤ_[p]) := ⟨h_v.unit⁻¹, rfl⟩
      rwa [PadicInt.isUnit_iff] at this
    have h_sub : c - 1 = (u - v) * ↑h_v.unit⁻¹ := by
      show u * ↑h_v.unit⁻¹ - 1 = (u - v) * ↑h_v.unit⁻¹
      rw [sub_mul]
      congr 1
      exact h_v.mul_val_inv.symm
    rw [h_sub, norm_mul, hv_inv_norm, mul_one]
    have hker : u - v ∈ RingHom.ker (PadicInt.toZModPow e) := by
      rw [RingHom.mem_ker, map_sub, h_cong, sub_self]
    rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hker
    obtain ⟨k, hk⟩ := hker
    rw [hk, norm_mul]
    calc
      _ ≤ ‖(p : ℤ_[p]) ^ e‖ * 1 :=
        mul_le_mul_of_nonneg_left (PadicInt.norm_le_one k) (norm_nonneg _)
      _ = ‖(p : ℤ_[p])‖ ^ e := by rw [mul_one, norm_pow]
      _ = _ := by rw [PadicInt.norm_p]; simp [zpow_neg, zpow_natCast]
  have hineq : (p : ℝ) ^ (-e : ℤ) < ‖(2 : ℤ_[p])‖² := by
    obtain hp2 | hp2 := eq_or_ne p 2
    ·
      subst hp2
      simp only [h_e, ↓reduceIte]
      rw [show (2 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) by norm_cast]
      rw [PadicInt.norm_p]
      simp
      norm_num
    ·
      simp only [h_e, ite_eq_right hp2]
      have h2norm : ‖(2 : ℤ_[p])‖ = 1 := by
        rw [PadicInt.norm_def]
        norm_cast
        change ‖((2 : ℕ) : ℚ_[p])‖ = 1
        rw [show ((2 : ℕ) : ℚ_[p]) = ((2 : ℚ) : ℚ_[p]) by push_cast; ring]
        rw [Padic.eq_padicNorm]
        suffices h : padicNorm p 2 = 1 by exact_mod_cast h
        rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_cast]
        rw [padicNorm.nat_eq_one_iff]
        intro h
        exact hp2 (Nat.le_antisymm (Nat.le_of_dvd (by omega) h)
          (Fact.out : Nat.Prime p).two_le)
      rw [h2norm, one_pow]
      simp only [Nat.cast_one, zpow_neg_one]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : Nat.Prime p).one_lt)
  let F : Polynomial ℤ_[p] := Polynomial.X² - Polynomial.C c
  have hhensel_cond : ‖Polynomial.aeval (1 : ℤ_[p]) F‖ <
    ‖Polynomial.aeval (1 : ℤ_[p]) F.derivative‖ ^ 2 := by
    have hF_eval : Polynomial.aeval (1 : ℤ_[p]) F = 1 - c := by
      simp [F, Polynomial.aeval_def]
    have hF_deriv : Polynomial.aeval (1 : ℤ_[p]) F.derivative = 2 := by
      simp [F, Polynomial.aeval_def, Polynomial.derivative_sub, Polynomial.derivative_pow,
        Polynomial.derivative_X, Polynomial.derivative_C]
    rw [hF_eval, hF_deriv, norm_sub_rev]
    exact lt_of_le_of_lt hc_norm hineq
  obtain ⟨w, hw_eq, _, _, _⟩ := hensels_lemma hhensel_cond
  have hw_sq : w² = c := by
    simp only [F, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] at hw_eq
    exact sub_eq_zero.mp hw_eq
  have hw_ne : w ≠ 0 := by
    intro h
    rw [h, zero_pow (by norm_num : 2 ≠ 0)] at hw_sq
    rw [← hw_sq] at hc_unit
    exact not_isUnit_zero hc_unit
  have h_unit_inv : (↑h_v.unit⁻¹ : ℤ_[p]) * ↑h_v.unit = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hu_eq : u = w² * ↑h_v.unit := by
    rw [hw_sq, mul_assoc, h_unit_inv, mul_one]
  refine ⟨(w : ℚ_[p]), fun h => hw_ne (Subtype.val_injective h), ?_⟩
  have h1 : (u : ℚ_[p]) = ((w² * ↑h_v.unit : ℤ_[p]) : ℚ_[p]) := congrArg _ hu_eq
  rw [h1]
  push_cast
  rw [h_v.unit_spec]
  ring

/--
[exists_prime_approx_units](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/SquareClassApprox.lean)
-/
@[path]
private lemma exists_prime_approx_units_path
  {n : ℕ} {p : Fin n → ℕ} [h_p : ∀ i : Fin n, Fact (Nat.Prime (p ⟨i, i.isLt⟩))]
  {u : (i : Fin n) → ℚ_[p ⟨i, i.isLt⟩]}
-- given
  (h_inj : p.Injective)
  (h_unit : ∀ i : Fin n, ‖u i‖ = 1) :
-- imply
  ∃ p₀ : ℕ, Nat.Prime p₀ ∧ (∀ i : Fin n, p₀ ≠ p[i]) ∧
    ∀ i : Fin n, @PadicSameSquareClass p[i] (h_p i) (↑(p₀ : ℚ)) (u i) := by
-- proof
  have hu_le : ∀ i, ‖u i‖ ≤ 1 := fun i => le_of_eq (h_unit i)
  let u_int : (i : Fin n) → ℤ_[p ⟨i, i.isLt⟩] := fun i => ⟨u i, hu_le i⟩
  have hu_isunit : ∀ i, IsUnit (u_int i) := by
    intro i
    have := h_p i
    rw [PadicInt.isUnit_iff]
    exact h_unit i
  let e (i : Fin n) : ℕ := if p[i] = 2 then 3 else 1
  let moduli (i : Fin n) : ℕ := p[i] ^ e i
  let targets (i : Fin n) : ℕ :=
    @ZMod.val (p[i] ^ e i) (@PadicInt.toZModPow p[i] (h_p i) (e i) (u_int i))
  have hmoduli_coprime : (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).Pairwise
    (Function.onFun Nat.Coprime moduli) :=
    fun i _ j _ hij => Nat.coprime_pow_primes _ _ (h_p i).out (h_p j).out (fun h => hij (h_inj h))
  have hmoduli_ne : ∀ i ∈ Finset.univ, moduli i ≠ 0 :=
    fun i _ => pow_ne_zero _ (h_p i).out.ne_zero
  obtain ⟨z, hz⟩ := Nat.chineseRemainderOfFinset targets moduli
    Finset.univ hmoduli_ne hmoduli_coprime
  have htarget_coprime : ∀ i, (targets i).Coprime (moduli i) := by
    intro i
    have := h_p i
    exact ZMod.val_coe_unit_coprime ((hu_isunit i).map (PadicInt.toZModPow (e i))).unit
  have hz_coprime_each : ∀ i, z.Coprime (moduli i) := by
    intro i
    rw [Nat.Coprime, (hz i (Finset.mem_univ i)).gcd_eq]
    exact htarget_coprime i
  let m := ∏ i : Fin n, moduli i
  have hm_ne : m ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => hmoduli_ne i (Finset.mem_univ i))
  have hz_coprime_m : z.Coprime m := Nat.Coprime.prod_right (fun i _ => hz_coprime_each i)
  let bound := Finset.univ.sup p
  obtain ⟨p₀, hp₀_gt, hp₀_prime, hp₀_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq bound hm_ne hz_coprime_m
  have hp₀_ne : ∀ i : Fin n, p₀ ≠ p[i] := by
    intro i h
    have hle : p[i] ≤ bound := Finset.le_sup (Finset.mem_univ i) (f := p)
    omega
  refine ⟨p₀, hp₀_prime, hp₀_ne, fun i => ?_⟩
  have : Fact (p[i].Prime) := h_p i
  have : NeZero (p[i] ^ e i) := ⟨pow_ne_zero _ (h_p i).out.ne_zero⟩
  have hmod_dvd : moduli i ∣ m := Finset.dvd_prod_of_mem moduli (Finset.mem_univ i)
  have hp₀_target : p₀ ≡ targets i [MOD moduli i] :=
    (hp₀_mod.of_dvd hmod_dvd).trans (hz i (Finset.mem_univ i))
  have hcong : @PadicInt.toZModPow p[i] (h_p i) (e i) (p₀ : ℤ_[p ⟨i, i.isLt⟩]) =
    @PadicInt.toZModPow p[i] (h_p i) (e i) (u_int i) := by
    have h1 : @PadicInt.toZModPow p[i] (h_p i) (e i) (p₀ : ℤ_[p ⟨i, i.isLt⟩]) =
      (p₀ : ZMod (p[i] ^ e i)) := map_natCast _ p₀
    have h2 : (p₀ : ZMod (p[i] ^ e i)) = ((targets i : ℕ) : ZMod (p[i] ^ e i)) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hp₀_target
    have h3 : ((targets i : ℕ) : ZMod (p[i] ^ e i)) =
      @PadicInt.toZModPow p[i] (h_p i) (e i) (u_int i) := by
      show ((@PadicInt.toZModPow p[i] (h_p i) (e i) (u_int i)).val :
        ZMod (p[i] ^ e i)) =
        @PadicInt.toZModPow p[i] (h_p i) (e i) (u_int i)
      simp [ZMod.natCast_val]
    rw [h1, h2, h3]
  have hp₀_unit : IsUnit (p₀ : ℤ_[p ⟨i, i.isLt⟩]) := by
    rw [PadicInt.isUnit_iff]
    have : (p₀ : ℚ_[p ⟨i, i.isLt⟩]) = ((p₀ : ℚ) : ℚ_[p ⟨i, i.isLt⟩]) := by
      push_cast
      ring
    rw [show ‖(p₀ : ℤ_[p ⟨i, i.isLt⟩])‖ = ‖(p₀ : ℚ_[p ⟨i, i.isLt⟩])‖ from rfl, this, Padic.eq_padicNorm]
    exact_mod_cast @padicNorm.padicNorm_of_prime_of_ne p[i] p₀ (h_p i) ⟨hp₀_prime⟩
      (hp₀_ne i).symm
  have hsq := padic_unit_square_class_of_congr_path
    (p := p[i]) (e := e i) (u := (p₀ : ℤ_[p ⟨i, i.isLt⟩])) (v := u_int i)
    (h_u := hp₀_unit) (h_v := hu_isunit i) (h_e := rfl) (h_cong := hcong)
  convert hsq using 1
  ·
    push_cast
    ring

/--
[padic_unit_norm_of_prod_div](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/SquareClassApprox.lean)
-/
@[path]
private lemma padic_unit_norm_of_prod_div_path
  {n : ℕ} {p : Fin n → ℕ} [∀ i : Fin n, Fact (Nat.Prime (p ⟨i, i.isLt⟩))]
  {x_fin : (i : Fin n) → ℚ_[p ⟨i, i.isLt⟩]} {y : ℚ}
-- given
  (h_x : ∀ i : Fin n, x_fin i ≠ 0)
  (h_norm : ∀ i : Fin n, ‖(↑y : ℚ_[p ⟨i, i.isLt⟩])‖ = ‖x_fin i‖) :
-- imply
  ∀ i : Fin n, ‖(↑y : ℚ_[p ⟨i, i.isLt⟩]) * (x_fin i)⁻¹‖ = 1 := by
-- proof
  intro i
  rw [norm_mul, h_norm i, norm_inv, mul_inv_cancel₀]
  exact norm_ne_zero_iff.mpr (h_x i)

/--
[lemma_11_11](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/SquareClassApprox.lean)
-/
@[path]
private lemma lemma_11_11_path
  {n : ℕ} {p : Fin n → ℕ} [h_p : ∀ i : Fin n, Fact (Nat.Prime (p ⟨i, i.isLt⟩))]
  {x_fin : (i : Fin n) → ℚ_[p ⟨i, i.isLt⟩]} {s : Bool} {r : ℝ}
-- given
  (h_inj : p.Injective)
  (h_x : ∀ i : Fin n, x_fin i ≠ 0)
  (h_r : s = true → r ≠ 0) :
-- imply
  ∃ x : ℚ, x ≠ 0 ∧
    (∀ i : Fin n, @PadicSameSquareClass p[i] (h_p i) (↑x) (x_fin i)) ∧
    (s = true → RealSameSquareClass (↑x : ℝ) r) ∧
    (∃ exceptions : Finset ℕ, exceptions.card ≤ 1 ∧
      ∀ (q : ℕ) (_ : Fact (Nat.Prime q)), q ∉ (Finset.image p Finset.univ) →
        q ∉ exceptions → ‖(↑x : ℚ_[q])‖ = 1) := by
-- proof
  let vals (i : Fin n) : ℤ := @Padic.valuation p[i] (h_p i) (x_fin i)
  let prod_val : ℚ := ∏ i : Fin n, (p[i] : ℚ) ^ vals[i]
  have hprod_ne : prod_val ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact zpow_ne_zero _ (Nat.cast_ne_zero.mpr (h_p i).out.ne_zero)
  have hprod_pos : 0 < prod_val := by
    apply Finset.prod_pos
    intro i _
    exact zpow_pos (Nat.cast_pos.mpr (h_p i).out.pos) _
  let negSign : Bool := s && decide (r < 0)
  let y : ℚ := if negSign = true then -prod_val else prod_val
  have hy_ne : y ≠ 0 := by
    simp only [y, negSign]
    split_ifs <;> simp [hprod_ne]
  have hy_norm : ∀ i : Fin n, ‖(↑y : ℚ_[p ⟨i, i.isLt⟩])‖ = ‖x_fin i‖ := by
    intro i
    have := h_p i
    change ‖(↑y : ℚ_[p[i]])‖ = ‖x_fin i‖
    rw [Padic.eq_padicNorm]
    have hpn_y : padicNorm p[i] y = padicNorm p[i] prod_val := by
      simp only [y, negSign]
      split_ifs <;> simp [padicNorm.neg]
    have hprod : padicNorm p[i] (∏ j : Fin n, (p[j] : ℚ) ^ vals[j]) =
        padicNorm p[i] ((p[i] : ℚ) ^ vals[i]) := by
      exact padicNorm_prod_at_prime_path (n := n) (p := p) (v := vals) (i := i)
        (h_p := h_p) (h_inj := h_inj)
    rw [hpn_y, hprod, padicNorm_prime_self_zpow_path (p := p[i]) (v := vals[i]),
      show vals[i] = @Padic.valuation p[i] (h_p i) (x_fin i) from rfl]
    rw [Padic.norm_eq_zpow_neg_valuation (h_x i)]
    push_cast
    rfl
  have hu_unit : ∀ i : Fin n, ‖(↑y : ℚ_[p ⟨i, i.isLt⟩]) * (x_fin i)⁻¹‖ = 1 :=
    padic_unit_norm_of_prod_div_path (n := n) (p := p) (x_fin := x_fin) (y := y)
      (h_x := h_x) (h_norm := hy_norm)
  let u' : (i : Fin n) → ℚ_[p ⟨i, i.isLt⟩] := fun i => ↑y * (x_fin i)⁻¹
  obtain ⟨p₀, hp₀_prime, hp₀_not_in, hp₀_sq⟩ :=
    exists_prime_approx_units_path (n := n) (p := p) (u := u')
      (h_p := h_p) (h_inj := h_inj) (h_unit := hu_unit)
  refine ⟨(p₀ : ℚ) * y, ?_, ?_, ?_, ?_⟩
  ·
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hp₀_prime.ne_zero) hy_ne
  ·
    intro i
    have := h_p i
    exact square_class_mul_of_div_path (p := p[i]) (r := (p₀ : ℚ)) (s := y)
      (x := x_fin i) (h_x := h_x i) (h_s := hy_ne) (h := hp₀_sq i)
  ·
    intro hinfS
    apply real_same_sign_same_square_class_path
    push_cast
    have hp₀_pos : (0 : ℝ) < (p₀ : ℝ) := Nat.cast_pos.mpr hp₀_prime.pos
    have hprod_pos_r : (0 : ℝ) < (prod_val : ℝ) := Rat.cast_pos.mpr hprod_pos
    show 0 < ↑p₀ * ↑y * r
    show 0 < ↑↑p₀ * (↑y : ℝ) * r
    have h_neg : negSign = decide (r < 0) := by
      simp only [negSign, hinfS, Bool.true_and]
    simp only [y]
    rw [h_neg]
    obtain hlt | hlt := lt_or_ge r 0
    ·
      simp [hlt]
      have h1 : (↑p₀ : ℝ) * -(prod_val : ℝ) < 0 := by nlinarith
      nlinarith [mul_neg_of_neg_of_pos h1 (neg_pos.mpr hlt)]
    ·
      have hnot : ¬ r < 0 := not_lt_of_ge hlt
      simp [hnot]
      exact mul_pos (mul_pos hp₀_pos hprod_pos_r)
        (lt_of_le_of_ne hlt (Ne.symm (h_r hinfS)))
  ·
    refine ⟨{p₀}, Finset.card_singleton p₀ ▸ le_refl 1, ?_⟩
    intro q hq_prime hq_not_in_S hq_ne_p₀
    have := hq_prime
    rw [Padic.eq_padicNorm]
    rw [show (↑p₀ * y : ℚ) = (↑p₀ : ℚ) * y by norm_cast]
    rw [padicNorm.mul]
    have hq_ne : q ≠ p₀ := by
      simp at hq_ne_p₀
      exact hq_ne_p₀
    rw [@padicNorm.padicNorm_of_prime_of_ne q p₀ hq_prime ⟨hp₀_prime⟩ hq_ne, one_mul]
    have hpn_y : padicNorm q y = padicNorm q prod_val := by
      simp only [y, negSign]
      split_ifs <;> simp [padicNorm.neg]
    rw [hpn_y, show prod_val = ∏ i : Fin n, (p[i] : ℚ) ^ vals[i] from rfl]
    rw [show (1 : ℝ) = ↑(1 : ℚ) by simp]
    congr 1
    exact padicNorm_prod_primes_eq_one_path (n := n) (p := p) (v := vals) (q := q)
      (h_p := h_p)
      (h_not := fun i h_eq =>
        hq_not_in_S (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h_eq.symm⟩))

/--
[PadicSameSquareClass.refl](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/SquareClassApprox.lean)
-/
public abbrev PadicSameSquareClass.refl
  {p : ℕ} [Fact (Nat.Prime p)]
  {a : ℚ_[p]}
  (_ : a ≠ 0) :
  PadicSameSquareClass p a a :=
  main (p := p) (a := a)

/--
[PadicSameSquareClass.trans](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/SquareClassApprox.lean)
-/
public abbrev PadicSameSquareClass.trans
  {p : ℕ} [Fact (Nat.Prime p)]
  {a b c : ℚ_[p]}
  (h0 : PadicSameSquareClass p a b)
  (h1 : PadicSameSquareClass p b c) :
  PadicSameSquareClass p a c :=
  trans_path (p := p) (a := a) (b := b) (c := c) (h_ab := h0) (h_bc := h1)

/--
[square_class_mul_of_div](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/SquareClassApprox.lean)
-/
public abbrev square_class_mul_of_div
  {p : ℕ} [Fact (Nat.Prime p)]
  {r s : ℚ} {x : ℚ_[p]}
  (hx : x ≠ 0) (hs : (s : ℚ) ≠ 0)
  (h : PadicSameSquareClass p (↑r : ℚ_[p]) ((↑s : ℚ_[p]) * x⁻¹)) :
  PadicSameSquareClass p (↑(r * s) : ℚ_[p]) x :=
  square_class_mul_of_div_path (p := p) (r := r) (s := s) (x := x)
    (h_x := hx) (h_s := hs) (h := h)

/--
[real_same_sign_same_square_class](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/SquareClassApprox.lean)
-/
public abbrev real_same_sign_same_square_class
  {a b : ℝ}
  (_ : a ≠ 0) (_ : b ≠ 0) (hab : 0 < a * b) :
  RealSameSquareClass a b :=
  real_same_sign_same_square_class_path (a := a) (b := b) (h_ab := hab)

/--
[padicValRat_prime_zpow](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/SquareClassApprox.lean)
-/
public abbrev padicValRat_prime_zpow
  {p : ℕ} [hp : Fact (Nat.Prime p)]
  {v : ℤ} :
  padicValRat p ((p : ℚ) ^ v) = v :=
  padicValRat_prime_zpow_path (p := p) (v := v)

/--
[padicNorm_prime_self_zpow](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/SquareClassApprox.lean)
-/
public abbrev padicNorm_prime_self_zpow
  {p : ℕ} [hp : Fact (Nat.Prime p)]
  {v : ℤ} :
  padicNorm p ((p : ℚ) ^ v) = (p : ℚ) ^ Neg.neg v :=
  padicNorm_prime_self_zpow_path (p := p) (v := v)

/--
[padicNorm_prime_zpow_ne](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/SquareClassApprox.lean)
-/
public abbrev padicNorm_prime_zpow_ne
  {p q : ℕ} [hp : Fact (Nat.Prime p)] [hq : Fact (Nat.Prime q)]
  {v : ℤ}
  (hpq : p ≠ q) :
  padicNorm q ((p : ℚ) ^ v) = 1 :=
  padicNorm_prime_zpow_ne_path (p := p) (q := q) (v := v) (h_ne := hpq)

/--
[padicNorm_prod_at_prime](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/SquareClassApprox.lean)
-/
public abbrev padicNorm_prod_at_prime
  {n : ℕ}
  {primes : Fin n → ℕ}
  {vals : Fin n → ℤ}
  {i : Fin n}
  (hp : ∀ i, Fact (Nat.Prime (primes i)))
  (hinj : primes.Injective) :
  padicNorm (primes i) (∏ j : Fin n, (primes j : ℚ) ^ vals j) =
    padicNorm (primes i) ((primes i : ℚ) ^ vals i) :=
  padicNorm_prod_at_prime_path (n := n) (p := primes) (v := vals) (i := i)
    (h_p := hp) (h_inj := hinj)

/--
[padicNorm_prod_primes_eq_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/SquareClassApprox.lean)
-/
public abbrev padicNorm_prod_primes_eq_one
  {n : ℕ}
  {primes : Fin n → ℕ}
  {vals : Fin n → ℤ}
  {q : ℕ}
  [hq : Fact (Nat.Prime q)]
  (hp : ∀ i, Fact (Nat.Prime (primes i)))
  (hq_not : ∀ i, q ≠ primes i) :
  padicNorm q (∏ i : Fin n, (primes i : ℚ) ^ vals i) = 1 :=
  padicNorm_prod_primes_eq_one_path (n := n) (p := primes) (v := vals) (q := q)
    (h_p := hp) (h_not := hq_not)

/--
[padic_unit_square_class_of_congr](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/SquareClassApprox.lean)
-/
public abbrev padic_unit_square_class_of_congr
  {p : ℕ} [Fact (Nat.Prime p)]
  {u v : ℤ_[p]}
  {e : ℕ}
  (hu : IsUnit u) (hv : IsUnit v)
  (he : e = if p = 2 then 3 else 1)
  (hcong : PadicInt.toZModPow e u = PadicInt.toZModPow e v) :
  PadicSameSquareClass p (u : ℚ_[p]) (v : ℚ_[p]) :=
  padic_unit_square_class_of_congr_path (p := p) (e := e) (u := u) (v := v)
    (h_u := hu) (h_v := hv) (h_e := he) (h_cong := hcong)

/--
[exists_prime_approx_units](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/SquareClassApprox.lean)
-/
public abbrev exists_prime_approx_units
  {n : ℕ}
  {primes : Fin n → ℕ}
  (hp : ∀ i, Fact (Nat.Prime (primes i)))
  (hinj : primes.Injective)
  {u : (i : Fin n) → ℚ_[primes i]}
  (hu_unit : ∀ i, ‖u i‖ = 1) :
  ∃ p₀ : ℕ, Nat.Prime p₀ ∧ (∀ i, p₀ ≠ primes i) ∧
    ∀ i, @PadicSameSquareClass (primes i) (hp i) (↑(p₀ : ℚ)) (u i) :=
  exists_prime_approx_units_path (n := n) (p := primes) (u := u)
    (h_p := hp) (h_inj := hinj) (h_unit := hu_unit)

/--
[padic_unit_norm_of_prod_div](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/SquareClassApprox.lean)
-/
public abbrev padic_unit_norm_of_prod_div
  {n : ℕ}
  {primes : Fin n → ℕ}
  (hp : ∀ i, Fact (Nat.Prime (primes i)))
  (_ : primes.Injective)
  {x_fin : (i : Fin n) → ℚ_[primes i]}
  {y : ℚ}
  (hx_fin : ∀ i, x_fin i ≠ 0)
  (_ : y ≠ 0)
  (hy_norm : ∀ i, ‖(↑y : ℚ_[primes i])‖ = ‖x_fin i‖) :
  ∀ i, ‖(↑y : ℚ_[primes i]) * (x_fin i)⁻¹‖ = 1 :=
  padic_unit_norm_of_prod_div_path (n := n) (p := primes) (x_fin := x_fin) (y := y)
    (h_x := hx_fin) (h_norm := hy_norm)

/--
[lemma_11_11](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/SquareClassApprox.lean)
-/
public abbrev lemma_11_11
  {n : ℕ}
  {primes : Fin n → ℕ}
  (hp : ∀ i, Fact (Nat.Prime (primes i)))
  (hinj : primes.Injective)
  {x_fin : (i : Fin n) → ℚ_[primes i]}
  {infInS : Bool}
  {x_inf : ℝ}
  (hx_fin : ∀ i, x_fin i ≠ 0)
  (hx_inf : infInS = true → x_inf ≠ 0) :
  ∃ x : ℚ, x ≠ 0 ∧
    (∀ i, @PadicSameSquareClass (primes i) (hp i) (↑x) (x_fin i)) ∧
    (infInS = true → RealSameSquareClass (↑x : ℝ) x_inf) ∧
    (∃ exceptions : Finset ℕ, exceptions.card ≤ 1 ∧
      ∀ (q : ℕ) (_ : Fact (Nat.Prime q)), q ∉ (Finset.image primes Finset.univ) →
        q ∉ exceptions → ‖(↑x : ℚ_[q])‖ = 1) :=
  lemma_11_11_path (n := n) (p := primes) (x_fin := x_fin) (s := infInS) (r := x_inf)
    (h_p := hp) (h_inj := hinj) (h_x := hx_fin) (h_r := hx_inf)


-- created on 2026-10-23
-- updated on 2026-12-21
