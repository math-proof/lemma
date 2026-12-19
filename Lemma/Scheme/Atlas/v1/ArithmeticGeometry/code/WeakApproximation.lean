module
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.ArithmeticGeometry.code.WeakApproximation
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open Filter Topology


/--
[rat_dense_in_padic](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/WeakApproximation.lean)
-/
@[path]
private lemma main
  {p : ℕ} [Fact (Nat.Prime p)] :
-- imply
  DenseRange (fun x : ℚ => (x : ℚ_[p])) :=
-- proof
  Padic.denseRange_ratCast p

/--
[AbsoluteValue.denseRange_algebraMap_pi](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/WeakApproximation.lean)
-/
@[path]
private lemma denseRange_algebraMap_pi_path
  [Field R]
  [Fintype ι]
  {v : ι → AbsoluteValue R ℝ}
-- given
  (h : ∀ i, (v i).IsNontrivial)
  (h' : Pairwise fun i j => ¬(v i).IsEquiv (v j)) :
-- imply
  DenseRange (algebraMap R ((i : ι) → WithAbs (v i))) := by
-- proof
  set_option backward.isDefEq.respectTransparency false in
  classical
  refine Metric.denseRange_iff.mpr fun z r hr ↦ ?_
  choose a hx using AbsoluteValue.exists_one_lt_lt_one_pi_of_not_isEquiv h h'
  let y := fun n ↦ ∑ i, 1 / (1 + (a i)⁻¹ ^ n) * WithAbs.equiv (v i) (z i)
  have : atTop.Tendsto
    (fun n (i : ι) ↦ (WithAbs.equiv (v i)).symm (y n)) (𝓝 z) := by
    refine tendsto_pi_nhds.mpr fun u ↦ ?_
    simp_rw [← Fintype.sum_pi_single u z, y, map_sum, map_mul]
    refine tendsto_finsetSum _ fun w _ ↦ ?_
    if hw : u = w then
      rw [← hw, Pi.single_eq_same]
      have : (v u) (a u)⁻¹ < 1 := by simpa [← inv_pow, inv_lt_one_iff₀] using .inr (hx u).1
      simpa using (WithAbs.tendsto_one_div_one_add_pow_nhds_one this).mul_const (z u)
    else
      rw [Pi.single_eq_of_ne (M := fun i ↦ WithAbs (v i)) hw (z w)]
      have haw_pos : 0 < (v u) (a w) := by
        apply (v u).pos_iff.2
        intro ha
        have h1 : (v w) (a w) = 0 := by rw [ha]; simp
        linarith [(hx w).1]
      have hu : 1 < (v u) (a w)⁻¹ := by
        rw [map_inv₀, one_lt_inv_iff₀]
        exact ⟨haw_pos, (hx w).2 u hw⟩
      have := (v u).tendsto_div_one_add_pow_nhds_zero hu
      simp_rw [← WithAbs.norm_toAbs_eq] at this
      simpa using (tendsto_zero_iff_norm_tendsto_zero.2 this).mul_const
        ((WithAbs.equiv (v u)).symm (WithAbs.equiv (v w) (z w)))
  let ⟨N, h⟩ := Metric.tendsto_atTop.1 this r hr
  exact ⟨y N, dist_comm z (algebraMap R _ (y N)) ▸ h N le_rfl⟩

/--
[AbsoluteValue.denseRange_coe_completion_pi](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/WeakApproximation.lean)
-/
@[path]
private lemma denseRange_coe_completion_pi_path
  [Field R]
  [Fintype ι]
  {v : ι → AbsoluteValue R ℝ}
-- given
  (h : ∀ i, (v i).IsNontrivial)
  (h' : Pairwise fun i j => ¬(v i).IsEquiv (v j)) :
-- imply
  DenseRange (fun (x : R) (i : ι) => (UniformSpace.Completion.coe' (WithAbs.toAbs (v i) x) : (v i).Completion)) :=
-- proof
  (DenseRange.piMap (fun _ => UniformSpace.Completion.denseRange_coe)).comp
    (denseRange_algebraMap_pi_path h h')
    (Continuous.piMap fun _ => UniformSpace.Completion.continuous_coe _)

/--
[PlaceQ.absValue_isNontrivial_finite](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/WeakApproximation.lean)
-/
@[path]
private lemma absValue_isNontrivial_finite_path
  {p : Nat.Primes} :
-- imply
  (PlaceQ.absValue (.finite p)).IsNontrivial := by
-- proof
  obtain ⟨p, hp⟩ := p
  simp only [PlaceQ.absValue]
  have : Fact (Nat.Prime p) := ⟨hp⟩
  use p
  simp only [Rat.AbsoluteValue.padic_eq_padicNorm]
  rw [padicNorm.padicNorm_p hp.one_lt]
  push_cast
  exact ⟨Nat.cast_ne_zero.mpr hp.ne_zero,
    ne_of_lt (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr hp.one_lt))⟩

/--
[PlaceQ.absValue_isNontrivial_infinite](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/WeakApproximation.lean)
-/
@[path]
private lemma absValue_isNontrivial_infinite_path :
-- imply
  (PlaceQ.absValue .infinite).IsNontrivial :=
-- proof
  ⟨2, by simp [PlaceQ.absValue, Rat.AbsoluteValue.real_eq_abs]⟩

/--
[PlaceQ.absValue_isNontrivial](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/WeakApproximation.lean)
-/
@[path]
private lemma absValue_isNontrivial_path
  {v : PlaceQ} :
-- imply
  v.absValue.IsNontrivial := by
-- proof
  cases v with
  | finite p => exact absValue_isNontrivial_finite_path (p := p)
  | infinite => exact absValue_isNontrivial_infinite_path

/--
[PlaceQ.padic_not_equiv_real](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/WeakApproximation.lean)
-/
@[path]
private lemma padic_not_equiv_real_path
  {p : ℕ} [Fact (Nat.Prime p)] :
-- imply
  ¬(Rat.AbsoluteValue.padic p).IsEquiv Rat.AbsoluteValue.real := by
-- proof
  intro h
  have h1 := (h p 1).mp
  simp only [Rat.AbsoluteValue.padic_eq_padicNorm, Rat.AbsoluteValue.real_eq_abs, map_one] at h1
  rw [padicNorm.padicNorm_p (Fact.out : Nat.Prime p).one_lt] at h1
  push_cast at h1
  have hq_inv_le : (p : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : Nat.Prime p).one_lt.le)
  have h2 := h1 hq_inv_le
  rw [abs_of_pos (by exact_mod_cast (Fact.out : Nat.Prime p).pos : (0 : ℝ) < p)] at h2
  linarith [show (1 : ℝ) < p by exact_mod_cast (Fact.out : Nat.Prime p).one_lt]

/--
[PlaceQ.padic_not_equiv_padic](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/WeakApproximation.lean)
-/
@[path]
private lemma padic_not_equiv_padic_path
  {p q : ℕ} [Fact (Nat.Prime p)] [Fact (Nat.Prime q)]
-- given
  (h₀ : p ≠ q) :
-- imply
  ¬(Rat.AbsoluteValue.padic p).IsEquiv (Rat.AbsoluteValue.padic q) := by
-- proof
  intro h
  have h1 := (h q p).mpr
  simp only [Rat.AbsoluteValue.padic_eq_padicNorm] at h1
  rw [padicNorm.padicNorm_of_prime_of_ne h₀,
    padicNorm.padicNorm_p (Fact.out : Nat.Prime p).one_lt,
    padicNorm.padicNorm_of_prime_of_ne h₀.symm,
    padicNorm.padicNorm_p (Fact.out : Nat.Prime q).one_lt] at h1
  push_cast at h1
  have hq_inv_le : (q : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : Nat.Prime q).one_lt.le)
  have h2 := h1 hq_inv_le
  have hp_inv_lt : (p : ℝ)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : Nat.Prime p).one_lt)
  linarith

/--
[PlaceQ.absValue_pairwise_not_equiv](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/WeakApproximation.lean)
-/
@[path]
private lemma absValue_pairwise_not_equiv_path :
-- imply
  ∀ v w : PlaceQ, v ≠ w → ¬v.absValue.IsEquiv w.absValue := by
-- proof
  intro v w hvw
  cases v with
  | finite p =>
    cases w with
    | finite q =>
      simp only [PlaceQ.absValue]
      have hpq : p ≠ q := fun h => hvw (by rw [h])
      have hpq_val : p.val ≠ q.val := fun h => hpq (Subtype.val_injective h)
      have : Fact (Nat.Prime p.val) := ⟨p.property⟩
      have : Fact (Nat.Prime q.val) := ⟨q.property⟩
      exact padic_not_equiv_padic_path hpq_val
    | infinite =>
      simp only [PlaceQ.absValue]
      have : Fact (Nat.Prime p.val) := ⟨p.property⟩
      exact padic_not_equiv_real_path (p := p.val)
  | infinite =>
    cases w with
    | finite q =>
      simp only [PlaceQ.absValue]
      have : Fact (Nat.Prime q.val) := ⟨q.property⟩
      exact fun h => padic_not_equiv_real_path (p := q.val) h.symm
    | infinite => exact absurd rfl hvw

/--
[weak_approximation_rationals](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/WeakApproximation.lean)
-/
@[path]
private lemma weak_approximation_rationals_path
  [Fintype ι]
  {v : ι → PlaceQ}
-- given
  (h : v.Injective) :
-- imply
  DenseRange (fun (x : ℚ) (i : ι) => (UniformSpace.Completion.coe' (WithAbs.toAbs (v i).absValue x) : (v i).absValue.Completion)) := by
-- proof
  apply denseRange_coe_completion_pi_path
  ·
    intro i
    exact absValue_isNontrivial_path (v := v i)
  ·
    intro i j hij
    exact absValue_pairwise_not_equiv_path (v i) (v j) (fun heq => hij (h heq))

/--
[strong_approximation_integers](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/WeakApproximation.lean)
-/
@[path]
private lemma strong_approximation_integers_path
  [Fintype ι]
  [DecidableEq ι]
  {p : ι → ℕ} [∀ i, Fact (Nat.Prime (p i))]
-- given
  (h : p.Injective) :
-- imply
  DenseRange (fun (z : ℤ) (i : ι) => (z : ℤ_[p i])) := by
-- proof
  rw [Metric.denseRange_iff]
  intro x r hr
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr (by norm_num : (1 / 2 : ℝ) < 1)
  let a (i : ι) : ℕ := ZMod.val (PadicInt.toZModPow n (x i))
  have hcoprime : (↑(Finset.univ : Finset ι) : Set ι).Pairwise
    (Function.onFun Nat.Coprime (fun i => p i ^ n)) := by
    intro i _ j _ hij
    exact Nat.coprime_pow_primes n n (Fact.out : Nat.Prime (p i)) (Fact.out : Nat.Prime (p j)) (fun heq => hij (h heq))
  have h'' : ∀ i ∈ (Finset.univ : Finset ι), (fun i => p i ^ n) i ≠ 0 :=
    fun i _ => pow_ne_zero n (Fact.out : Nat.Prime (p i)).ne_zero
  obtain ⟨z, hz⟩ := Nat.chineseRemainderOfFinset a (fun i => p i ^ n) Finset.univ h'' hcoprime
  refine ⟨(z : ℤ), ?_⟩
  rw [dist_pi_lt_iff hr]
  intro i
  have hzi := hz i (Finset.mem_univ i)
  have hzmod : (z : ZMod (p i ^ n)) = ((a i : ℕ) : ZMod (p i ^ n)) := by
    rwa [ZMod.natCast_eq_natCast_iff]
  have ha : ((a i : ℕ) : ZMod (p i ^ n)) = PadicInt.toZModPow n (x i) := by
    simp only [a, ZMod.natCast_val, ZMod.cast_id']
    rfl
  have hmod : PadicInt.toZModPow n ((z : ℤ) : ℤ_[p i]) = PadicInt.toZModPow n (x i) := by
    rw [map_intCast]
    push_cast
    rw [hzmod, ha]
  calc
    _ ≤ (p i : ℝ) ^ (-n : ℤ) := by
      rw [dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow]
      simp only [RingHom.mem_ker, map_sub]
      exact sub_eq_zero.mpr hmod.symm
    _ = 1 / (p i : ℝ) ^ n := by rw [zpow_neg, zpow_natCast, one_div]
    _ ≤ (2⁻¹ : ℝ) ^ n := by
      rw [one_div, ← inv_pow]
      exact pow_le_pow_left₀ (by positivity)
        (inv_anti₀ (by positivity : (0 : ℝ) < 2)
          (by exact_mod_cast (Fact.out : Nat.Prime (p i)).two_le)) n
    _ = (1 / 2 : ℝ) ^ n := by rw [one_div]
    _ < r := hn



public abbrev rat_dense_in_padic
  {p : ℕ}
  [Fact (Nat.Prime p)] :
-- imply
  DenseRange (fun x : ℚ => (x : ℚ_[p])) :=
-- proof
  main

public abbrev AbsoluteValue.denseRange_coe_completion_pi
  [Field R]
  [Fintype ι]
  {v : ι → AbsoluteValue R ℝ}
-- given
  (hnt : ∀ i, (v i).IsNontrivial)
  (hne : Pairwise fun i j => ¬(v i).IsEquiv (v j)) :
-- imply
  DenseRange (fun (x : R) (i : ι) => (UniformSpace.Completion.coe' (WithAbs.toAbs (v i) x) : (v i).Completion)) :=
-- proof
  denseRange_coe_completion_pi_path hnt hne

public abbrev PlaceQ.absValue_isNontrivial_finite
  {p : Nat.Primes} :
-- imply
  (PlaceQ.absValue (.finite p)).IsNontrivial :=
-- proof
  absValue_isNontrivial_finite_path (p := p)

public abbrev PlaceQ.absValue_isNontrivial_infinite :
-- imply
  (PlaceQ.absValue .infinite).IsNontrivial :=
-- proof
  absValue_isNontrivial_infinite_path

public abbrev PlaceQ.absValue_isNontrivial
  {v : PlaceQ} :
-- imply
  v.absValue.IsNontrivial :=
-- proof
  absValue_isNontrivial_path (v := v)

public abbrev PlaceQ.padic_not_equiv_real
  {p : ℕ}
  [hp : Fact (Nat.Prime p)] :
-- imply
  ¬(Rat.AbsoluteValue.padic p).IsEquiv Rat.AbsoluteValue.real :=
-- proof
  padic_not_equiv_real_path (p := p)

public abbrev PlaceQ.padic_not_equiv_padic
  {p q : ℕ}
  [hp : Fact (Nat.Prime p)]
  [hq : Fact (Nat.Prime q)]
-- given
  (hpq : p ≠ q) :
-- imply
  ¬(Rat.AbsoluteValue.padic p).IsEquiv (Rat.AbsoluteValue.padic q) :=
-- proof
  padic_not_equiv_padic_path hpq

public abbrev PlaceQ.absValue_pairwise_not_equiv :
-- imply
  ∀ v w : PlaceQ, v ≠ w → ¬v.absValue.IsEquiv w.absValue :=
-- proof
  absValue_pairwise_not_equiv_path

public abbrev weak_approximation_rationals
  [Fintype ι]
  {v : ι → PlaceQ}
-- given
  (hv : v.Injective) :
-- imply
  DenseRange (fun (x : ℚ) (i : ι) => (UniformSpace.Completion.coe' (WithAbs.toAbs (v i).absValue x) : (v i).absValue.Completion)) :=
-- proof
  weak_approximation_rationals_path hv

public abbrev strong_approximation_integers
  [Fintype ι]
  [DecidableEq ι]
  {p : ι → ℕ}
  [hp : ∀ i, Fact (Nat.Prime (p i))]
-- given
  (hinj : p.Injective) :
-- imply
  DenseRange (fun (z : ℤ) (i : ι) => (z : ℤ_[p i])) :=
-- proof
  strong_approximation_integers_path hinj


-- created on 2026-10-23
-- updated on 2026-12-18
