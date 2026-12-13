module
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.ComplexVariables.code.Lecture2
open Real Complex


public abbrev exp_add_prop1
  {z w : ℂ} :
-- imply
  exp (z + w) = exp z * exp w :=
-- proof
  exp_add z w

/--
[exp_add_prop1](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ComplexVariables/code/Lecture2.lean)
-/
@[path]
private lemma main
  {z w : ℂ} :
-- imply
  exp (z + w) = exp z * exp w :=
-- proof
  exp_add_prop1

public abbrev rpow_eq_exp_mul_log
  {b x : ℝ}
-- given
  (hb : b > 0) :
-- imply
  b ^ x = Real.exp (x * Real.log b) := by
-- proof
  rw [rpow_def_of_pos hb, mul_comm]

/--
[rpow_eq_exp_mul_log](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ComplexVariables/code/Lecture2.lean)
-/
@[path]
private lemma rpow_eq_exp_mul_log_path
  {b x : ℝ}
-- given
  (hb : b > 0) :
-- imply
  b ^ x = Real.exp (x * Real.log b) :=
-- proof
  rpow_eq_exp_mul_log hb

public abbrev rpow_add_mul
  {b x y : ℝ}
-- given
  (hb : b > 0) :
-- imply
  b ^ (x + y) = b ^ x * b ^ y :=
-- proof
  rpow_add hb x y

/--
[rpow_add_mul](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ComplexVariables/code/Lecture2.lean)
-/
@[path]
private lemma rpow_add_mul_path
  {b x y : ℝ}
-- given
  (hb : b > 0) :
-- imply
  b ^ (x + y) = b ^ x * b ^ y :=
-- proof
  rpow_add_mul hb

public abbrev primitiveUnitRoot_isPrimitiveRoot
  {n : ℕ}
-- given
  (hn : n ≠ 0) :
-- imply
  IsPrimitiveRoot (primitiveUnitRoot n) n :=
-- proof
  Complex.isPrimitiveRoot_exp n hn

/--
[primitiveUnitRoot_isPrimitiveRoot](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ComplexVariables/code/Lecture2.lean)
-/
@[path]
private lemma primitiveUnitRoot_isPrimitiveRoot_path
  {n : ℕ}
-- given
  (hn : n ≠ 0) :
-- imply
  IsPrimitiveRoot (primitiveUnitRoot n) n :=
-- proof
  primitiveUnitRoot_isPrimitiveRoot hn

public abbrev roots_of_unity_eq_powers_of_primitiveUnitRoot
  {n : ℕ}
  {z : ℂ}
-- given
  (hn : n > 0) :
-- imply
  z ^ n = 1 ↔ ∃ k : Fin n, z = primitiveUnitRoot n ^ (k : ℕ) := by
-- proof
  have hne : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
  have hprim := primitiveUnitRoot_isPrimitiveRoot hne
  constructor
  ·
    intro hz
    have : NeZero n := ⟨hne⟩
    obtain ⟨i, hi, hiz⟩ := hprim.eq_pow_of_pow_eq_one hz
    exact ⟨⟨i, hi⟩, hiz.symm⟩
  ·
    rintro ⟨k, rfl⟩
    show (primitiveUnitRoot n ^ (k : ℕ)) ^ n = 1
    unfold primitiveUnitRoot
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    refine ⟨(k : ℤ), ?_⟩
    push_cast
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hne
    field_simp

/--
[roots_of_unity_eq_powers_of_primitiveUnitRoot](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ComplexVariables/code/Lecture2.lean)
-/
@[path]
private lemma roots_of_unity_eq_powers_of_primitiveUnitRoot_path
  {n : ℕ}
  {z : ℂ}
-- given
  (hn : n > 0) :
-- imply
  z ^ n = 1 ↔ ∃ k : Fin n, z = primitiveUnitRoot n ^ (k : ℕ) :=
-- proof
  roots_of_unity_eq_powers_of_primitiveUnitRoot hn

public abbrev Complex.log_mul_eq_add_log_add_int
  {z₁ z₂ : ℂ}
-- given
  (hz₁ : z₁ ≠ 0)
  (hz₂ : z₂ ≠ 0) :
-- imply
  ∃ n : ℤ, n ∈ ({-1, 0, 1} : Set ℤ) ∧ Complex.log (z₁ * z₂) = Complex.log z₁ + Complex.log z₂ + ↑n * (2 * ↑π * I) := by
-- proof
  have h1 : Complex.exp (Complex.log (z₁ * z₂)) = Complex.exp (Complex.log z₁ + Complex.log z₂) := by
    rw [Complex.exp_log (mul_ne_zero hz₁ hz₂), Complex.exp_add, Complex.exp_log hz₁,
      Complex.exp_log hz₂]
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.mp h1
  refine ⟨n, ?_, hn⟩
  have him_n : arg (z₁ * z₂) = arg z₁ + arg z₂ + n * (2 * π) := by
    have := congr_arg Complex.im hn
    simp [log_im] at this
    linarith
  have hpi : (0 : ℝ) < π := pi_pos
  have hn_bound : -3 * π < n * (2 * π) ∧ n * (2 * π) < 3 * π := by
    constructor <;> nlinarith [neg_pi_lt_arg (z₁ * z₂), arg_le_pi (z₁ * z₂),
      neg_pi_lt_arg z₁, neg_pi_lt_arg z₂, arg_le_pi z₁, arg_le_pi z₂]
  have hn_le : n ≤ 1 := by
    by_contra h
    push Not at h
    have : (2 : ℝ) ≤ n := by exact_mod_cast h
    nlinarith
  have hn_ge : -1 ≤ n := by
    by_contra h
    push Not at h
    have : n ≤ -2 := by omega
    have : (n : ℝ) ≤ -2 := by exact_mod_cast this
    nlinarith
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

/--
[log_mul_eq_add_log_add_int](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ComplexVariables/code/Lecture2.lean)
-/
@[path]
private lemma log_mul_eq_add_log_add_int
  {z₁ z₂ : ℂ}
-- given
  (hz₁ : z₁ ≠ 0)
  (hz₂ : z₂ ≠ 0) :
-- imply
  ∃ n : ℤ, n ∈ ({-1, 0, 1} : Set ℤ) ∧ Complex.log (z₁ * z₂) = Complex.log z₁ + Complex.log z₂ + ↑n * (2 * ↑π * I) :=
-- proof
  Complex.log_mul_eq_add_log_add_int hz₁ hz₂


-- created on 2026-10-23
-- updated on 2026-12-14
