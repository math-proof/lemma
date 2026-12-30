module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.QuadraticGaussSumFive
open scoped MetaMathlibExt
open MetaMathlibExt
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[exp_two](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
@[path]
private lemma main : Complex.exp (2 * (Real.pi : ℂ) * Complex.I) = 1 := by
  have harg :
      2 * (Real.pi : ℂ) * Complex.I = ((2 * Real.pi : ℝ) : ℂ) * Complex.I := by
    simp
  rw [harg, Complex.exp_ofReal_mul_I, Real.cos_two_pi, Real.sin_two_pi]
  simp


/--
[exp_two](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
public abbrev MetaMathlibExt.exp_two := @_root_.main


/--
[exp_nat](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
@[path]
private lemma exp_nat_path (m : ℕ) :
  Complex.exp (((m : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) = 1 := by
  induction m with
  | zero =>
    have h0 : (((0 : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) = 0 := by
      simp
    rw [h0, Complex.exp_zero]
  | succ n ih =>
    have hsucc :
        (((n + 1 : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) =
          (((n : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) +
            (2 * (Real.pi : ℂ) * Complex.I) := by
      simp
      ring
    rw [hsucc, Complex.exp_add, ih, main, mul_one]


/--
[exp_nat](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
public abbrev MetaMathlibExt.exp_nat := @_root_.exp_nat_path


/--
[exp_neg_nat](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
@[path]
private lemma exp_neg_nat_path (m : ℕ) :
  Complex.exp (-(((m : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I))) = 1 := by
  have hpos :
      Complex.exp (((m : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) = 1 :=
    exp_nat_path m
  have hadd :
      (-(((m : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I))) +
        ((((m : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I))) = 0 := by
    ring
  have hmul :
      Complex.exp (-(((m : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I))) *
        Complex.exp (((m : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) = 1 := by
    rw [←Complex.exp_add, hadd, Complex.exp_zero]
  rw [hpos, mul_one] at hmul
  exact hmul


/--
[exp_neg_nat](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
public abbrev MetaMathlibExt.exp_neg_nat := @_root_.exp_neg_nat_path


/--
[add_five](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
@[path]
private lemma add_five_path (a : ℤ) :
  quadraticGaussSum5 (a + 5) = quadraticGaussSum5 a := by
  unfold quadraticGaussSum5
  apply Finset.sum_congr rfl
  intro n hn
  have harg :
      2 * (Real.pi : ℂ) * Complex.I * ((a + 5 : ℤ) : ℂ) * (n : ℂ) ^ 2 / 5 =
        2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (n : ℂ) ^ 2 / 5 +
          (n : ℂ) ^ 2 * (2 * (Real.pi : ℂ) * Complex.I) := by
    simp
    ring
  have hexp :
      Complex.exp ((n : ℂ) ^ 2 * (2 * (Real.pi : ℂ) * Complex.I)) = 1 := by
    have h :
        Complex.exp (((n ^ 2 : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) = 1 :=
      exp_nat_path (n ^ 2)
    simpa [Nat.cast_pow] using h
  rw [harg, Complex.exp_add, hexp, mul_one]


/--
[add_five](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
public abbrev MetaMathlibExt.add_five := @_root_.add_five_path


/--
[sub_five](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
@[path]
private lemma sub_five_path (a : ℤ) :
  quadraticGaussSum5 (a - 5) = quadraticGaussSum5 a := by
  unfold quadraticGaussSum5
  apply Finset.sum_congr rfl
  intro n hn
  have harg :
      2 * (Real.pi : ℂ) * Complex.I * ((a - 5 : ℤ) : ℂ) * (n : ℂ) ^ 2 / 5 =
        2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (n : ℂ) ^ 2 / 5 +
          (-((n : ℂ) ^ 2 * (2 * (Real.pi : ℂ) * Complex.I))) := by
    simp
    ring
  have hexp :
      Complex.exp (-((n : ℂ) ^ 2 * (2 * (Real.pi : ℂ) * Complex.I))) = 1 := by
    have h :
        Complex.exp (-(((n ^ 2 : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I))) = 1 :=
      exp_neg_nat_path (n ^ 2)
    simpa [Nat.cast_pow] using h
  rw [harg, Complex.exp_add, hexp, mul_one]


/--
[sub_five](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
public abbrev MetaMathlibExt.sub_five := @_root_.sub_five_path


/--
[nat_add_lemma](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
@[path]
private lemma nat_add_lemma_path (r : ℤ) (m : ℕ) :
  quadraticGaussSum5 (r + 5 * (m : ℤ)) = quadraticGaussSum5 r := by
  induction m with
  | zero => simp
  | succ n ih =>
    have h : r + 5 * (((n + 1 : ℕ) : ℤ)) = (r + 5 * (n : ℤ)) + 5 := by
      simp
      ring
    rw [h, add_five_path, ih]


/--
[nat_add_lemma](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
public abbrev MetaMathlibExt.nat_add_lemma := @_root_.nat_add_lemma_path


/--
[nat_sub_lemma](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
@[path]
private lemma nat_sub_lemma_path (r : ℤ) (m : ℕ) :
  quadraticGaussSum5 (r - 5 * (m : ℤ)) = quadraticGaussSum5 r := by
  induction m with
  | zero => simp
  | succ n ih =>
    have h : r - 5 * (((n + 1 : ℕ) : ℤ)) = (r - 5 * (n : ℤ)) - 5 := by
      simp
      ring
    rw [h, sub_five_path, ih]


/--
[nat_sub_lemma](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
public abbrev MetaMathlibExt.nat_sub_lemma := @_root_.nat_sub_lemma_path


/--
[gauss_period_int](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
@[path]
private lemma gauss_period_int_path (r q : ℤ) :
  quadraticGaussSum5 (r + 5 * q) = quadraticGaussSum5 r := by
  cases q with
  | ofNat n =>
    have heq : Int.ofNat n = ((n : ℕ) : ℤ) := rfl
    rw [heq]
    exact nat_add_lemma_path r n
  | negSucc n =>
    have heq : Int.negSucc n = -(((n + 1 : ℕ) : ℤ)) := rfl
    rw [heq]
    have harg : r + 5 * (-(((n + 1 : ℕ) : ℤ))) = r - 5 * ((n + 1 : ℕ) : ℤ) := by
      ring
    rw [harg]
    exact nat_sub_lemma_path r (n + 1)


/--
[gauss_period_int](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
public abbrev MetaMathlibExt.gauss_period_int := @_root_.gauss_period_int_path


/--
[term_nat](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
@[path]
private lemma term_nat_path (k n : ℕ) :
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((k : ℕ) : ℂ) * (n : ℂ) ^ 2 / 5) =
    gaussFifthRoot ((k * n ^ 2) % 5) := by
  have h1 : ((k : ℕ) : ℂ) * (n : ℂ) ^ 2 = ((k * n ^ 2 : ℕ) : ℂ) := by
    rw [←Nat.cast_pow, ←Nat.cast_mul]
  have hdiv : 5 * ((k * n ^ 2) / 5) + (k * n ^ 2) % 5 = k * n ^ 2 :=
    Nat.div_add_mod (k * n ^ 2) 5
  have h2 :
      ((k * n ^ 2 : ℕ) : ℂ) =
        5 * (((k * n ^ 2) / 5 : ℕ) : ℂ) + (((k * n ^ 2) % 5 : ℕ) : ℂ) := by
    have hcast := congrArg (fun m : ℕ => (m : ℂ)) hdiv
    simpa [Nat.cast_add, Nat.cast_mul] using hcast.symm
  have harg :
      2 * (Real.pi : ℂ) * Complex.I * ((k : ℕ) : ℂ) * (n : ℂ) ^ 2 / 5 =
        (((k * n ^ 2) % 5 : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / 5) +
          (((k * n ^ 2) / 5 : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    calc 2 * (Real.pi : ℂ) * Complex.I * ((k : ℕ) : ℂ) * (n : ℂ) ^ 2 / 5 =
        2 * (Real.pi : ℂ) * Complex.I * (((k : ℕ) : ℂ) * (n : ℂ) ^ 2) / 5 := by ring
      _ = 2 * (Real.pi : ℂ) * Complex.I * ((k * n ^ 2 : ℕ) : ℂ) / 5 := by rw [h1]
      _ = 2 * (Real.pi : ℂ) * Complex.I *
          (5 * (((k * n ^ 2) / 5 : ℕ) : ℂ) + (((k * n ^ 2) % 5 : ℕ) : ℂ)) / 5 := by
          rw [h2]
      _ = (((k * n ^ 2) % 5 : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / 5) +
          (((k * n ^ 2) / 5 : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
  have hexp :
      Complex.exp ((((k * n ^ 2) / 5 : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) = 1 :=
    exp_nat_path ((k * n ^ 2) / 5)
  unfold gaussFifthRoot
  rw [harg, Complex.exp_add, hexp, mul_one]


/--
[term_nat](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
public abbrev MetaMathlibExt.term_nat := @_root_.term_nat_path


/--
[hc1](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
@[path]
private lemma hc1_path : 1 + 4 * Real.cos (2 * Real.pi / 5) = √5 := by
  have hcos5 := Real.cos_pi_div_five
  have hdouble :
      Real.cos (2 * (Real.pi / 5)) = 2 * Real.cos (Real.pi / 5) ^ 2 - 1 :=
    Real.cos_two_mul (Real.pi / 5)
  have h2pi : 2 * Real.pi / 5 = 2 * (Real.pi / 5) := by ring
  have hsq : (√5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [h2pi, hdouble, hcos5]
  ring_nf
  rw [hsq]
  ring


/--
[hc1](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
public abbrev MetaMathlibExt.hc1 := @_root_.hc1_path


/--
[hc2](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
@[path]
private lemma hc2_path : 1 + 4 * Real.cos (4 * Real.pi / 5) = -√5 := by
  have hcos5 := Real.cos_pi_div_five
  have h4pi : 4 * Real.pi / 5 = Real.pi - Real.pi / 5 := by ring
  have hcos4 :
      Real.cos (4 * Real.pi / 5) = -Real.cos (Real.pi / 5) := by
    rw [h4pi, Real.cos_sub, Real.cos_pi, Real.sin_pi]
    simp
  rw [hcos4, hcos5]
  ring


/--
[hc2](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
public abbrev MetaMathlibExt.hc2 := @_root_.hc2_path


/--
[hcos84](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
@[path]
private lemma hcos84_path :
  Real.cos (8 * Real.pi / 5) = Real.cos (2 * Real.pi / 5) := by
  have h : 8 * Real.pi / 5 = 2 * Real.pi - 2 * Real.pi / 5 := by ring
  rw [h, Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi]
  simp


/--
[hcos84](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
public abbrev MetaMathlibExt.hcos84 := @_root_.hcos84_path


/--
[hsin84](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
@[path]
private lemma hsin84_path :
  Real.sin (8 * Real.pi / 5) = -Real.sin (2 * Real.pi / 5) := by
  have h : 8 * Real.pi / 5 = 2 * Real.pi - 2 * Real.pi / 5 := by ring
  rw [h, Real.sin_sub, Real.cos_two_pi, Real.sin_two_pi]
  simp


/--
[hsin84](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
public abbrev MetaMathlibExt.hsin84 := @_root_.hsin84_path


/--
[hcos63](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
@[path]
private lemma hcos63_path :
  Real.cos (6 * Real.pi / 5) = Real.cos (4 * Real.pi / 5) := by
  have h : 6 * Real.pi / 5 = 2 * Real.pi - 4 * Real.pi / 5 := by ring
  rw [h, Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi]
  simp


/--
[hcos63](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
public abbrev MetaMathlibExt.hcos63 := @_root_.hcos63_path


/--
[hsin63](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
@[path]
private lemma hsin63_path :
  Real.sin (6 * Real.pi / 5) = -Real.sin (4 * Real.pi / 5) := by
  have h : 6 * Real.pi / 5 = 2 * Real.pi - 4 * Real.pi / 5 := by ring
  rw [h, Real.sin_sub, Real.cos_two_pi, Real.sin_two_pi]
  simp


/--
[hsin63](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
public abbrev MetaMathlibExt.hsin63 := @_root_.hsin63_path


/--
[E0](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
@[path]
private lemma E0_path : gaussFifthRoot 0 = 1 := by
  unfold gaussFifthRoot
  simp [Complex.exp_zero]


/--
[E0](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
public abbrev MetaMathlibExt.E0 := @_root_.E0_path


/--
[E1](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
@[path]
private lemma E1_path :
  gaussFifthRoot 1 =
    ((Real.cos (2 * Real.pi / 5) : ℝ) : ℂ) +
      ((Real.sin (2 * Real.pi / 5) : ℝ) : ℂ) * Complex.I := by
  have harg :
      ((1 : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / 5) =
        ((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I := by
    simp
    ring
  unfold gaussFifthRoot
  rw [harg, Complex.exp_ofReal_mul_I]


/--
[E1](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
public abbrev MetaMathlibExt.E1 := @_root_.E1_path


/--
[E2](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
@[path]
private lemma E2_path :
  gaussFifthRoot 2 =
    ((Real.cos (4 * Real.pi / 5) : ℝ) : ℂ) +
      ((Real.sin (4 * Real.pi / 5) : ℝ) : ℂ) * Complex.I := by
  have harg :
      ((2 : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / 5) =
        ((4 * Real.pi / 5 : ℝ) : ℂ) * Complex.I := by
    simp
    ring
  unfold gaussFifthRoot
  rw [harg, Complex.exp_ofReal_mul_I]


/--
[E2](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
public abbrev MetaMathlibExt.E2 := @_root_.E2_path


/--
[E3](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
@[path]
private lemma E3_path :
  gaussFifthRoot 3 =
    ((Real.cos (6 * Real.pi / 5) : ℝ) : ℂ) +
      ((Real.sin (6 * Real.pi / 5) : ℝ) : ℂ) * Complex.I := by
  have harg :
      ((3 : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / 5) =
        ((6 * Real.pi / 5 : ℝ) : ℂ) * Complex.I := by
    simp
    ring
  unfold gaussFifthRoot
  rw [harg, Complex.exp_ofReal_mul_I]


/--
[E3](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
public abbrev MetaMathlibExt.E3 := @_root_.E3_path


/--
[E4](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
@[path]
private lemma E4_path :
  gaussFifthRoot 4 =
    ((Real.cos (8 * Real.pi / 5) : ℝ) : ℂ) +
      ((Real.sin (8 * Real.pi / 5) : ℝ) : ℂ) * Complex.I := by
  have harg :
      ((4 : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / 5) =
        ((8 * Real.pi / 5 : ℝ) : ℂ) * Complex.I := by
    simp
    ring
  unfold gaussFifthRoot
  rw [harg, Complex.exp_ofReal_mul_I]


/--
[E4](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
public abbrev MetaMathlibExt.E4 := @_root_.E4_path


/--
[E14](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
@[path]
private lemma E14_path :
  gaussFifthRoot 1 + gaussFifthRoot 4 =
    2 * ((Real.cos (2 * Real.pi / 5) : ℝ) : ℂ) := by
  rw [E1_path, E4_path, hcos84_path, hsin84_path]
  simp
  ring


/--
[E14](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
public abbrev MetaMathlibExt.E14 := @_root_.E14_path


/--
[E23](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
@[path]
private lemma E23_path :
  gaussFifthRoot 2 + gaussFifthRoot 3 =
    2 * ((Real.cos (4 * Real.pi / 5) : ℝ) : ℂ) := by
  rw [E2_path, E3_path, hcos63_path, hsin63_path]
  simp
  ring


/--
[E23](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
public abbrev MetaMathlibExt.E23 := @_root_.E23_path


/--
[S1E](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
@[path]
private lemma S1E_path :
  ((((gaussFifthRoot 0 + gaussFifthRoot 1) + gaussFifthRoot 4) +
    gaussFifthRoot 4) + gaussFifthRoot 1) =
    ((√5 : ℝ) : ℂ) := by
  have h1 :
      ((((gaussFifthRoot 0 + gaussFifthRoot 1) + gaussFifthRoot 4) +
        gaussFifthRoot 4) + gaussFifthRoot 1) =
        (1 : ℂ) + 4 * ((Real.cos (2 * Real.pi / 5) : ℝ) : ℂ) := by
    calc ((((gaussFifthRoot 0 + gaussFifthRoot 1) + gaussFifthRoot 4) +
        gaussFifthRoot 4) + gaussFifthRoot 1) =
        gaussFifthRoot 0 + 2 * (gaussFifthRoot 1 + gaussFifthRoot 4) := by ring
      _ = (1 : ℂ) + 2 * (2 * ((Real.cos (2 * Real.pi / 5) : ℝ) : ℂ)) := by
          rw [E0_path, E14_path]
      _ = (1 : ℂ) + 4 * ((Real.cos (2 * Real.pi / 5) : ℝ) : ℂ) := by ring
  calc ((((gaussFifthRoot 0 + gaussFifthRoot 1) + gaussFifthRoot 4) +
      gaussFifthRoot 4) + gaussFifthRoot 1) =
      (1 : ℂ) + 4 * ((Real.cos (2 * Real.pi / 5) : ℝ) : ℂ) := h1
    _ = ((1 + 4 * Real.cos (2 * Real.pi / 5) : ℝ) : ℂ) := by simp
    _ = ((√5 : ℝ) : ℂ) := by rw [hc1_path]


/--
[S1E](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
public abbrev MetaMathlibExt.S1E := @_root_.S1E_path


/--
[S2E](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
@[path]
private lemma S2E_path :
  ((((gaussFifthRoot 0 + gaussFifthRoot 2) + gaussFifthRoot 3) +
    gaussFifthRoot 3) + gaussFifthRoot 2) =
    -((√5 : ℝ) : ℂ) := by
  have h1 :
      ((((gaussFifthRoot 0 + gaussFifthRoot 2) + gaussFifthRoot 3) +
        gaussFifthRoot 3) + gaussFifthRoot 2) =
        (1 : ℂ) + 4 * ((Real.cos (4 * Real.pi / 5) : ℝ) : ℂ) := by
    calc ((((gaussFifthRoot 0 + gaussFifthRoot 2) + gaussFifthRoot 3) +
        gaussFifthRoot 3) + gaussFifthRoot 2) =
        gaussFifthRoot 0 + 2 * (gaussFifthRoot 2 + gaussFifthRoot 3) := by ring
      _ = (1 : ℂ) + 2 * (2 * ((Real.cos (4 * Real.pi / 5) : ℝ) : ℂ)) := by
          rw [E0_path, E23_path]
      _ = (1 : ℂ) + 4 * ((Real.cos (4 * Real.pi / 5) : ℝ) : ℂ) := by ring
  calc ((((gaussFifthRoot 0 + gaussFifthRoot 2) + gaussFifthRoot 3) +
      gaussFifthRoot 3) + gaussFifthRoot 2) =
      (1 : ℂ) + 4 * ((Real.cos (4 * Real.pi / 5) : ℝ) : ℂ) := h1
    _ = ((1 + 4 * Real.cos (4 * Real.pi / 5) : ℝ) : ℂ) := by simp
    _ = -((√5 : ℝ) : ℂ) := by
      rw [hc2_path]
      simp


/--
[S2E](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
public abbrev MetaMathlibExt.S2E := @_root_.S2E_path


/--
[sum1](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
@[path]
private lemma sum1_path : quadraticGaussSum5 1 = ((√5 : ℝ) : ℂ) := by
  have t0 :
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) *
        ((0 : ℕ) : ℂ) ^ 2 / 5) = gaussFifthRoot 0 := by
    have h := term_nat_path 1 0
    have hm : (1 * 0 ^ 2) % 5 = 0 := by decide
    rw [hm] at h
    simpa using h
  have t1 :
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) *
        ((1 : ℕ) : ℂ) ^ 2 / 5) = gaussFifthRoot 1 := by
    have h := term_nat_path 1 1
    have hm : (1 * 1 ^ 2) % 5 = 1 := by decide
    rw [hm] at h
    simpa using h
  have t2 :
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) *
        ((2 : ℕ) : ℂ) ^ 2 / 5) = gaussFifthRoot 4 := by
    have h := term_nat_path 1 2
    have hm : (1 * 2 ^ 2) % 5 = 4 := by decide
    rw [hm] at h
    simpa using h
  have t3 :
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) *
        ((3 : ℕ) : ℂ) ^ 2 / 5) = gaussFifthRoot 4 := by
    have h := term_nat_path 1 3
    have hm : (1 * 3 ^ 2) % 5 = 4 := by decide
    rw [hm] at h
    simpa using h
  have t4 :
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) *
        ((4 : ℕ) : ℂ) ^ 2 / 5) = gaussFifthRoot 1 := by
    have h := term_nat_path 1 4
    have hm : (1 * 4 ^ 2) % 5 = 1 := by decide
    rw [hm] at h
    simpa using h
  unfold quadraticGaussSum5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [t0, t1, t2, t3, t4]
  exact S1E_path


/--
[sum1](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
public abbrev MetaMathlibExt.sum1 := @_root_.sum1_path


/--
[sum2](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
@[path]
private lemma sum2_path : quadraticGaussSum5 2 = -((√5 : ℝ) : ℂ) := by
  have t0 :
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((2 : ℤ) : ℂ) *
        ((0 : ℕ) : ℂ) ^ 2 / 5) = gaussFifthRoot 0 := by
    have h := term_nat_path 2 0
    have hm : (2 * 0 ^ 2) % 5 = 0 := by decide
    rw [hm] at h
    simpa using h
  have t1 :
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((2 : ℤ) : ℂ) *
        ((1 : ℕ) : ℂ) ^ 2 / 5) = gaussFifthRoot 2 := by
    have h := term_nat_path 2 1
    have hm : (2 * 1 ^ 2) % 5 = 2 := by decide
    rw [hm] at h
    simpa using h
  have t2 :
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((2 : ℤ) : ℂ) *
        ((2 : ℕ) : ℂ) ^ 2 / 5) = gaussFifthRoot 3 := by
    have h := term_nat_path 2 2
    have hm : (2 * 2 ^ 2) % 5 = 3 := by decide
    rw [hm] at h
    simpa using h
  have t3 :
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((2 : ℤ) : ℂ) *
        ((3 : ℕ) : ℂ) ^ 2 / 5) = gaussFifthRoot 3 := by
    have h := term_nat_path 2 3
    have hm : (2 * 3 ^ 2) % 5 = 3 := by decide
    rw [hm] at h
    simpa using h
  have t4 :
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((2 : ℤ) : ℂ) *
        ((4 : ℕ) : ℂ) ^ 2 / 5) = gaussFifthRoot 2 := by
    have h := term_nat_path 2 4
    have hm : (2 * 4 ^ 2) % 5 = 2 := by decide
    rw [hm] at h
    simpa using h
  unfold quadraticGaussSum5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [t0, t1, t2, t3, t4]
  exact S2E_path


/--
[sum2](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
public abbrev MetaMathlibExt.sum2 := @_root_.sum2_path


/--
[sum3](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
@[path]
private lemma sum3_path : quadraticGaussSum5 3 = -((√5 : ℝ) : ℂ) := by
  have t0 :
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((3 : ℤ) : ℂ) *
        ((0 : ℕ) : ℂ) ^ 2 / 5) = gaussFifthRoot 0 := by
    have h := term_nat_path 3 0
    have hm : (3 * 0 ^ 2) % 5 = 0 := by decide
    rw [hm] at h
    simpa using h
  have t1 :
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((3 : ℤ) : ℂ) *
        ((1 : ℕ) : ℂ) ^ 2 / 5) = gaussFifthRoot 3 := by
    have h := term_nat_path 3 1
    have hm : (3 * 1 ^ 2) % 5 = 3 := by decide
    rw [hm] at h
    simpa using h
  have t2 :
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((3 : ℤ) : ℂ) *
        ((2 : ℕ) : ℂ) ^ 2 / 5) = gaussFifthRoot 2 := by
    have h := term_nat_path 3 2
    have hm : (3 * 2 ^ 2) % 5 = 2 := by decide
    rw [hm] at h
    simpa using h
  have t3 :
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((3 : ℤ) : ℂ) *
        ((3 : ℕ) : ℂ) ^ 2 / 5) = gaussFifthRoot 2 := by
    have h := term_nat_path 3 3
    have hm : (3 * 3 ^ 2) % 5 = 2 := by decide
    rw [hm] at h
    simpa using h
  have t4 :
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((3 : ℤ) : ℂ) *
        ((4 : ℕ) : ℂ) ^ 2 / 5) = gaussFifthRoot 3 := by
    have h := term_nat_path 3 4
    have hm : (3 * 4 ^ 2) % 5 = 3 := by decide
    rw [hm] at h
    simpa using h
  unfold quadraticGaussSum5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [t0, t1, t2, t3, t4]
  calc ((((gaussFifthRoot 0 + gaussFifthRoot 3) + gaussFifthRoot 2) +
      gaussFifthRoot 2) + gaussFifthRoot 3) =
      ((((gaussFifthRoot 0 + gaussFifthRoot 2) + gaussFifthRoot 3) +
        gaussFifthRoot 3) + gaussFifthRoot 2) := by ring
    _ = -((√5 : ℝ) : ℂ) := S2E_path


/--
[sum3](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
public abbrev MetaMathlibExt.sum3 := @_root_.sum3_path


/--
[sum4](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
@[path]
private lemma sum4_path : quadraticGaussSum5 4 = ((√5 : ℝ) : ℂ) := by
  have t0 :
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((4 : ℤ) : ℂ) *
        ((0 : ℕ) : ℂ) ^ 2 / 5) = gaussFifthRoot 0 := by
    have h := term_nat_path 4 0
    have hm : (4 * 0 ^ 2) % 5 = 0 := by decide
    rw [hm] at h
    simpa using h
  have t1 :
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((4 : ℤ) : ℂ) *
        ((1 : ℕ) : ℂ) ^ 2 / 5) = gaussFifthRoot 4 := by
    have h := term_nat_path 4 1
    have hm : (4 * 1 ^ 2) % 5 = 4 := by decide
    rw [hm] at h
    simpa using h
  have t2 :
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((4 : ℤ) : ℂ) *
        ((2 : ℕ) : ℂ) ^ 2 / 5) = gaussFifthRoot 1 := by
    have h := term_nat_path 4 2
    have hm : (4 * 2 ^ 2) % 5 = 1 := by decide
    rw [hm] at h
    simpa using h
  have t3 :
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((4 : ℤ) : ℂ) *
        ((3 : ℕ) : ℂ) ^ 2 / 5) = gaussFifthRoot 1 := by
    have h := term_nat_path 4 3
    have hm : (4 * 3 ^ 2) % 5 = 1 := by decide
    rw [hm] at h
    simpa using h
  have t4 :
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((4 : ℤ) : ℂ) *
        ((4 : ℕ) : ℂ) ^ 2 / 5) = gaussFifthRoot 4 := by
    have h := term_nat_path 4 4
    have hm : (4 * 4 ^ 2) % 5 = 4 := by decide
    rw [hm] at h
    simpa using h
  unfold quadraticGaussSum5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [t0, t1, t2, t3, t4]
  calc ((((gaussFifthRoot 0 + gaussFifthRoot 4) + gaussFifthRoot 1) +
      gaussFifthRoot 1) + gaussFifthRoot 4) =
      ((((gaussFifthRoot 0 + gaussFifthRoot 1) + gaussFifthRoot 4) +
        gaussFifthRoot 4) + gaussFifthRoot 1) := by ring
    _ = ((√5 : ℝ) : ℂ) := S1E_path


/--
[sum4](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
public abbrev MetaMathlibExt.sum4 := @_root_.sum4_path


/--
[leg1](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
@[path]
private lemma leg1_path : legendreSym 5 1 = 1 := by norm_num


/--
[leg1](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
public abbrev MetaMathlibExt.leg1 := @_root_.leg1_path


/--
[leg2](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
@[path]
private lemma leg2_path : legendreSym 5 2 = -1 := by norm_num


/--
[leg2](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
public abbrev MetaMathlibExt.leg2 := @_root_.leg2_path


/--
[leg3](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
@[path]
private lemma leg3_path : legendreSym 5 3 = -1 := by norm_num


/--
[leg3](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
public abbrev MetaMathlibExt.leg3 := @_root_.leg3_path


/--
[leg4](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
@[path]
private lemma leg4_path : legendreSym 5 4 = 1 := by norm_num


/--
[leg4](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
public abbrev MetaMathlibExt.leg4 := @_root_.leg4_path


/--
[case1](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
@[path]
private lemma case1_path :
  quadraticGaussSum5 1 =
    ((legendreSym 5 1 : ℤ) : ℂ) * ((√5 : ℝ) : ℂ) := by
  rw [leg1_path, sum1_path]
  simp


/--
[case1](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
public abbrev MetaMathlibExt.case1 := @_root_.case1_path


/--
[case2](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
@[path]
private lemma case2_path :
  quadraticGaussSum5 2 =
    ((legendreSym 5 2 : ℤ) : ℂ) * ((√5 : ℝ) : ℂ) := by
  rw [leg2_path, sum2_path]
  simp


/--
[case2](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
public abbrev MetaMathlibExt.case2 := @_root_.case2_path


/--
[case3](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
@[path]
private lemma case3_path :
  quadraticGaussSum5 3 =
    ((legendreSym 5 3 : ℤ) : ℂ) * ((√5 : ℝ) : ℂ) := by
  rw [leg3_path, sum3_path]
  simp


/--
[case3](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
public abbrev MetaMathlibExt.case3 := @_root_.case3_path


/--
[case4](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
@[path]
private lemma case4_path :
  quadraticGaussSum5 4 =
    ((legendreSym 5 4 : ℤ) : ℂ) * ((√5 : ℝ) : ℂ) := by
  rw [leg4_path, sum4_path]
  simp


/--
[case4](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
public abbrev MetaMathlibExt.case4 := @_root_.case4_path


/--
[quadraticGaussSum5_eval](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QuadraticGaussSumFive.lean)
-/
@[path]
private lemma quadraticGaussSum5_eval_path
  {k : ℤ}
-- given
  (hk : ¬ (5 : ℤ) ∣ k) :
-- imply
  quadraticGaussSum5 k =
    ((legendreSym 5 k : ℤ) : ℂ) * ((√5 : ℝ) : ℂ) := by
-- proof
  have hdiv : 5 * (k / 5) + k % 5 = k := by omega
  have hkk : k = (k % 5) + 5 * (k / 5) := by omega
  have hgauss : quadraticGaussSum5 k = quadraticGaussSum5 (k % 5) := by
    nth_rewrite 1 [hkk]
    exact gauss_period_int_path (k % 5) (k / 5)
  have hleg : legendreSym 5 k = legendreSym 5 (k % 5) := by
    have h := legendreSym.mod (p := 5) (a := k)
    simpa using h
  have hbounds : 0 ≤ k % 5 ∧ k % 5 < 5 := by omega
  have hne : k % 5 ≠ 0 := by omega
  have hcases : k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4 := by omega
  rcases hcases with h1|h2|h3|h4
  · rw [h1] at hgauss hleg; rw [hgauss, hleg]; exact case1_path
  · rw [h2] at hgauss hleg; rw [hgauss, hleg]; exact case2_path
  · rw [h3] at hgauss hleg; rw [hgauss, hleg]; exact case3_path
  · rw [h4] at hgauss hleg; rw [hgauss, hleg]; exact case4_path


-- created on 2026-10-20
-- updated on 2026-12-30