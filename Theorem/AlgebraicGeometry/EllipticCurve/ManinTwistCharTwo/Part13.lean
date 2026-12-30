module
public import Def.AlgebraicGeometry.EllipticCurve.ManinSequence
public import Theorem.Int.EllipticCurve.ManinSequence
public import Theorem.Polynomial.PrimitiveTripleManinProjectiveDegreeEllipticCurve.of.All_False.Ne_0
public import Theorem.Nat.FrobeniusTrace.eq.SubAddCardF1CardPoint.of.AffineF
public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Def.AlgebraicGeometry.EllipticCurve.ManinProjectiveDegree
public import Def.AlgebraicGeometry.EllipticCurve.PointCount
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Def.AlgebraicGeometry.EllipticCurve.ManinTwistCharTwo.Part14


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/AlgebraicGeometry/EllipticCurve/ManinTwistCharTwo.lean -/
/-
Authors: Adam Kiezun, Muse Spark 1.3, @toskua, Avocado, Codex
-/
/-!
# Manin's elementary proof in characteristic two

This file packages the ordinary and supersingular normal-form cases, following
Chahal--Soomro--Top, *Rocky Mountain J. Math.* 44 (2014).
-/
namespace MathlibExt.AlgebraicGeometry.EllipticCurve.ManinTwistCharTwo

noncomputable section

open Polynomial

open scoped CharTwo

open MathlibExt.AlgebraicGeometry.EllipticCurve.ManinProjectiveDegree

universe u

variable {F : Type u} [Field F]

private theorem ordinaryQ_y_ne_negY [CharP F 2]
    (W : WeierstrassCurve F) :
    (0 : RatFunc F) ≠
      (ordinaryTwist W).toAffine.negY (RatFunc.X ^ 3) 0 := by
  simp only [WeierstrassCurve.Affine.negY, ordinaryTwist, zero_add,
    sub_eq_add_neg, CharTwo.neg_eq]
  simpa only [add_zero] using
    (mul_ne_zero (RatFunc.X_ne_zero (K := F))
      (pow_ne_zero 3 (RatFunc.X_ne_zero (K := F)))).symm

private theorem ordinaryPoint_add_one [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] (n : ℤ) :
    ordinaryPoint W (n + 1) = ordinaryPoint W n + ordinaryQ W := by
  rw [ordinaryPoint, ordinaryPoint, add_one_zsmul]
  abel

private theorem ordinaryPoint_sub_one [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] (n : ℤ) :
    ordinaryPoint W (n - 1) = ordinaryPoint W n - ordinaryQ W := by
  have hstep := ordinaryPoint_add_one W (n - 1)
  rw [show n - 1 + 1 = n by ring] at hstep
  rw [hstep]
  abel

private theorem ordinaryD_zero [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] :
    ordinaryD W 0 = Nat.card F := by
  rw [ordinaryD, ordinaryPoint]
  simp only [zero_zsmul, add_zero, ordinaryPZero,
    WeierstrassCurve.Affine.Point.mk]
  have hx : ordinaryPaperX (ordinaryPZeroX (F := F)) =
      RatFunc.X ^ Nat.card F := by
    unfold ordinaryPaperX ordinaryPZeroX
    rw [show Nat.card F + 2 = 2 + Nat.card F by omega, pow_add]
    field_simp [RatFunc.X_ne_zero]
  rw [hx]
  change (RatFunc.num ((algebraMap F[X] (RatFunc F) X) ^ Nat.card F)).natDegree =
    Nat.card F
  rw [← map_pow, RatFunc.num_algebraMap, Polynomial.natDegree_X_pow]

private theorem intDegree_pow {x : RatFunc F} (hx : x ≠ 0) (n : ℕ) :
    (x ^ n).intDegree = (n : ℤ) * x.intDegree := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero n hx) hx, ih]
    push_cast
    ring

private theorem intDegree_pow_le_zero {x : RatFunc F} (hx : x.intDegree ≤ 0)
    (n : ℕ) : (x ^ n).intDegree ≤ 0 := by
  by_cases hx0 : x = 0
  · cases n <;> simp [hx0]
  rw [intDegree_pow hx0]
  exact mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg n) hx

private theorem intDegree_add_le_of_le {x y : RatFunc F} {m : ℤ}
    (hm : 0 ≤ m) (hx : x.intDegree ≤ m) (hy : y.intDegree ≤ m) :
    (x + y).intDegree ≤ m := by
  by_cases hxy : x + y = 0
  · simp [hxy, hm]
  by_cases hy0 : y = 0
  · simpa [hy0] using hx
  exact (RatFunc.intDegree_add_le hy0 hxy).trans (max_le hx hy)

private theorem intDegree_mul_le_of_le {x y : RatFunc F} {m n : ℤ}
    (hmn : 0 ≤ m + n) (hx : x.intDegree ≤ m) (hy : y.intDegree ≤ n) :
    (x * y).intDegree ≤ m + n := by
  by_cases hx0 : x = 0
  · simp [hx0, hmn]
  by_cases hy0 : y = 0
  · simp [hy0, hmn]
  rw [RatFunc.intDegree_mul hx0 hy0]
  exact add_le_add hx hy

private theorem intDegree_add_eq_left_of_lt {x y : RatFunc F}
    (hx0 : x ≠ 0) (hdegree : y.intDegree < x.intDegree) :
    (x + y).intDegree = x.intDegree := by
  by_cases hy0 : y = 0
  · simp [hy0]
  have hsum0 : x + y ≠ 0 := by
    intro hzero
    have hxy : x = -y := by linear_combination hzero
    have hdegrees := congrArg RatFunc.intDegree hxy
    rw [RatFunc.intDegree_neg] at hdegrees
    omega
  apply le_antisymm
  · exact (RatFunc.intDegree_add_le hy0 hsum0).trans
      (max_le le_rfl hdegree.le)
  · have hneg : -y ≠ 0 := neg_ne_zero.mpr hy0
    have hrecover : (x + y) + -y = x := by ring
    have hrecover0 : (x + y) + -y ≠ 0 := by rw [hrecover]; exact hx0
    have hbound := RatFunc.intDegree_add_le hneg hrecover0
    rw [hrecover, RatFunc.intDegree_neg] at hbound
    by_contra hnot
    have hlt : (x + y).intDegree < x.intDegree := lt_of_not_ge hnot
    omega

private theorem intDegree_C_div_X_sq_le_zero (b : F) :
    (RatFunc.C b / RatFunc.X ^ 2).intDegree ≤ 0 := by
  by_cases hb : b = 0
  · simp [hb]
  have hCb : RatFunc.C b ≠ 0 := by
    intro hzero
    apply hb
    apply RatFunc.C_injective
    simpa using hzero
  rw [RatFunc.intDegree_div hCb (pow_ne_zero 2 RatFunc.X_ne_zero)]
  rw [intDegree_pow RatFunc.X_ne_zero]
  simp

private theorem ordinary_paper_coordinates_equation [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF]
    {x y : RatFunc F} (hxy : (ordinaryTwist W).toAffine.Nonsingular x y) :
    ordinaryPaperY y ^ 2 + ordinaryPaperX x * ordinaryPaperY y =
      ordinaryPaperX x ^ 3 +
        (RatFunc.X + RatFunc.C W.a₆ / RatFunc.X ^ 2) * ordinaryPaperX x ^ 2 +
          RatFunc.C W.a₆ := by
  have heq := hxy.1
  rw [WeierstrassCurve.Affine.equation_iff] at heq
  simp only [ordinaryTwist] at heq
  unfold ordinaryPaperX ordinaryPaperY
  field_simp [RatFunc.X_ne_zero]
  linear_combination heq

private theorem ordinary_coefficient_intDegree_le_one (W : WeierstrassCurve F) :
    (RatFunc.X + RatFunc.C W.a₆ / RatFunc.X ^ 2).intDegree ≤ 1 := by
  exact intDegree_add_le_of_le (m := 1) (by norm_num) (by simp)
    ((intDegree_C_div_X_sq_le_zero W.a₆).trans (by norm_num))

private theorem ordinaryPaperY_intDegree_le_zero [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF]
    {x y : RatFunc F} (hxy : (ordinaryTwist W).toAffine.Nonsingular x y)
    (hx : (ordinaryPaperX x).intDegree ≤ 0) :
    (ordinaryPaperY y).intDegree ≤ 0 := by
  let r := ordinaryPaperX x
  let s := ordinaryPaperY y
  by_contra hsnot
  have hspos : 0 < s.intDegree := lt_of_not_ge hsnot
  have hs0 : s ≠ 0 := by
    intro hs
    rw [hs] at hspos
    simp at hspos
  have hs2 : (s ^ 2).intDegree = 2 * s.intDegree := by
    rw [intDegree_pow hs0]
    norm_num
  have hrs : (r * s).intDegree ≤ s.intDegree := by
    simpa using intDegree_mul_le_of_le (x := r) (y := s)
      (m := 0) (n := s.intDegree) (by simpa using hspos.le) hx le_rfl
  have hlhs : (s ^ 2 + r * s).intDegree = 2 * s.intDegree := by
    rw [intDegree_add_eq_left_of_lt (pow_ne_zero 2 hs0), hs2]
    omega
  have hr3 : (r ^ 3).intDegree ≤ 0 := intDegree_pow_le_zero hx 3
  have hr2 : (r ^ 2).intDegree ≤ 0 := intDegree_pow_le_zero hx 2
  have hmiddle :
      ((RatFunc.X + RatFunc.C W.a₆ / RatFunc.X ^ 2) * r ^ 2).intDegree ≤ 1 :=
    intDegree_mul_le_of_le (m := 1) (n := 0) (by norm_num)
      (ordinary_coefficient_intDegree_le_one W) hr2
  have hrhs :
      (r ^ 3 + (RatFunc.X + RatFunc.C W.a₆ / RatFunc.X ^ 2) * r ^ 2 +
        RatFunc.C W.a₆).intDegree ≤ 1 := by
    have hfirst := intDegree_add_le_of_le (m := 1) (by norm_num)
      (hr3.trans (by norm_num)) hmiddle
    exact intDegree_add_le_of_le (m := 1) (by norm_num) hfirst (by simp)
  have heq := ordinary_paper_coordinates_equation W hxy
  change s ^ 2 + r * s =
    r ^ 3 + (RatFunc.X + RatFunc.C W.a₆ / RatFunc.X ^ 2) * r ^ 2 +
      RatFunc.C W.a₆ at heq
  have hlhsLe : (s ^ 2 + r * s).intDegree ≤ 1 := by rw [heq]; exact hrhs
  rw [hlhs] at hlhsLe
  omega

private theorem ordinaryPaperX_addX_Q_eq [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF]
    {x y : RatFunc F} (hx : x ≠ RatFunc.X ^ 3) :
    ordinaryPaperX
      ((ordinaryTwist W).toAffine.addX x (RatFunc.X ^ 3)
        ((ordinaryTwist W).toAffine.slope x (RatFunc.X ^ 3) y 0)) =
      (ordinaryPaperY y /
        (ordinaryPaperX x - RatFunc.X)) ^ 2 +
        ordinaryPaperY y / (ordinaryPaperX x - RatFunc.X) +
          RatFunc.C W.a₆ / RatFunc.X ^ 2 + ordinaryPaperX x := by
  rw [WeierstrassCurve.Affine.slope_of_X_ne hx]
  simp only [WeierstrassCurve.Affine.addX, ordinaryTwist, sub_zero]
  unfold ordinaryPaperX ordinaryPaperY
  field_simp [RatFunc.X_ne_zero, hx]
  have htwo : (2 : RatFunc F) = 0 := CharTwo.two_eq_zero
  simp only [sub_eq_add_neg, CharTwo.neg_eq]
  linear_combination RatFunc.X ^ 3 * (x + RatFunc.X ^ 3) ^ 2 * htwo

private theorem ordinaryPaperX_addX_Q_intDegree_le_zero [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF]
    {x y : RatFunc F} (hxy : (ordinaryTwist W).toAffine.Nonsingular x y)
    (hxQ : x ≠ RatFunc.X ^ 3)
    (hx : (ordinaryPaperX x).intDegree ≤ 0) :
    (ordinaryPaperX
      ((ordinaryTwist W).toAffine.addX x (RatFunc.X ^ 3)
        ((ordinaryTwist W).toAffine.slope x (RatFunc.X ^ 3) y 0))).intDegree ≤ 0 := by
  let r := ordinaryPaperX x
  let s := ordinaryPaperY y
  change r.intDegree ≤ 0 at hx
  have hs : s.intDegree ≤ 0 := ordinaryPaperY_intDegree_le_zero W hxy hx
  have hdiff : r - RatFunc.X ≠ 0 := by
    intro hzero
    have hr : r = RatFunc.X := sub_eq_zero.mp hzero
    apply hxQ
    unfold r ordinaryPaperX at hr
    calc
      x = RatFunc.X * RatFunc.X ^ 2 :=
        (div_eq_iff (pow_ne_zero 2 RatFunc.X_ne_zero)).mp hr
      _ = RatFunc.X ^ 3 := by ring
  have hdiffDegree : (r - RatFunc.X).intDegree = 1 := by
    rw [show r - RatFunc.X = -RatFunc.X + r by ring]
    rw [intDegree_add_eq_left_of_lt (neg_ne_zero.mpr RatFunc.X_ne_zero)]
    · simp
    · rw [RatFunc.intDegree_neg]
      norm_num
      omega
  have hslope : (s / (r - RatFunc.X)).intDegree ≤ 0 := by
    by_cases hs0 : s = 0
    · simp [hs0]
    rw [RatFunc.intDegree_div hs0 hdiff, hdiffDegree]
    omega
  have hslope2 : ((s / (r - RatFunc.X)) ^ 2).intDegree ≤ 0 :=
    intDegree_pow_le_zero hslope 2
  rw [ordinaryPaperX_addX_Q_eq W hxQ]
  change ((s / (r - RatFunc.X)) ^ 2 + s / (r - RatFunc.X) +
    RatFunc.C W.a₆ / RatFunc.X ^ 2 + r).intDegree ≤ 0
  have hfirst := intDegree_add_le_of_le (m := 0) (by norm_num) hslope2 hslope
  have hsecond := intDegree_add_le_of_le (m := 0) (by norm_num) hfirst
    (intDegree_C_div_X_sq_le_zero W.a₆)
  exact intDegree_add_le_of_le (m := 0) (by norm_num) hsecond hx

private theorem ordinaryPaperX_Q_coordinate :
    ordinaryPaperX (RatFunc.X ^ 3 : RatFunc F) = RatFunc.X := by
  unfold ordinaryPaperX
  field_simp [RatFunc.X_ne_zero]

private theorem ordinaryBadAtInfinity_neg [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF]
    (P : (ordinaryTwist W).toAffine.Point) :
    ordinaryBadAtInfinity W (-P) ↔ ordinaryBadAtInfinity W P := by
  cases P with
  | zero => rfl
  | some x y hxy =>
    rw [WeierstrassCurve.Affine.Point.neg_some]
    rfl

private theorem ordinaryBadAtInfinity_add_Q [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF]
    {P : (ordinaryTwist W).toAffine.Point}
    (hP : ordinaryBadAtInfinity W P) :
    ordinaryBadAtInfinity W (P + ordinaryQ W) := by
  cases P with
  | zero => simp [ordinaryBadAtInfinity] at hP
  | some x y hxy =>
    change (ordinaryPaperX x).intDegree ≤ 0 at hP
    have hx : x ≠ RatFunc.X ^ 3 := by
      intro hx
      have hpaper : ordinaryPaperX x = RatFunc.X := by
        rw [hx, ordinaryPaperX_Q_coordinate]
      rw [hpaper] at hP
      norm_num at hP
    have hvertical :
      ¬(x = RatFunc.X ^ 3 ∧
        y = (ordinaryTwist W).toAffine.negY (RatFunc.X ^ 3) 0) :=
      fun h ↦ hx h.1
    rw [show ordinaryQ W = .some (RatFunc.X ^ 3) 0 _ from rfl]
    rw [WeierstrassCurve.Affine.Point.add_some hvertical]
    exact ordinaryPaperX_addX_Q_intDegree_le_zero W hxy hx hP

private theorem ordinaryBadAtInfinity_sub_Q [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF]
    {P : (ordinaryTwist W).toAffine.Point}
    (hP : ordinaryBadAtInfinity W P) :
    ordinaryBadAtInfinity W (P - ordinaryQ W) := by
  have hnegP : ordinaryBadAtInfinity W (-P) :=
    (ordinaryBadAtInfinity_neg W P).mpr hP
  have hadd := ordinaryBadAtInfinity_add_Q W hnegP
  rw [show P - ordinaryQ W = -(-P + ordinaryQ W) by abel]
  exact (ordinaryBadAtInfinity_neg W (-P + ordinaryQ W)).mpr hadd

private theorem ordinaryBadAtInfinity_add_Q_iff [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF]
    (P : (ordinaryTwist W).toAffine.Point) :
    ordinaryBadAtInfinity W (P + ordinaryQ W) ↔ ordinaryBadAtInfinity W P := by
  refine ⟨fun h ↦ ?_, ordinaryBadAtInfinity_add_Q W⟩
  have hsub := ordinaryBadAtInfinity_sub_Q W h
  simpa using hsub

private theorem ordinaryPaperX_pZeroX [Finite F] :
    ordinaryPaperX (ordinaryPZeroX (F := F)) = RatFunc.X ^ Nat.card F := by
  unfold ordinaryPaperX ordinaryPZeroX
  rw [show Nat.card F + 2 = 2 + Nat.card F by omega, pow_add]
  field_simp [RatFunc.X_ne_zero]

private theorem ordinaryPZero_not_badAtInfinity [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] :
    ¬ordinaryBadAtInfinity W (ordinaryPZero W) := by
  intro hbad
  change (ordinaryPaperX (ordinaryPZeroX (F := F))).intDegree ≤ 0 at hbad
  rw [ordinaryPaperX_pZeroX, intDegree_pow RatFunc.X_ne_zero] at hbad
  simp only [RatFunc.intDegree_X, mul_one] at hbad
  have hcard : (0 : ℤ) < Nat.card F := by exact_mod_cast Nat.card_pos
  omega

private theorem ordinaryPoint_not_badAtInfinity [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] (n : ℤ) :
    ¬ordinaryBadAtInfinity W (ordinaryPoint W n) := by
  refine Int.inductionOn' n 0 ?_ ?_ ?_
  · simpa [ordinaryPoint] using ordinaryPZero_not_badAtInfinity W
  · intro k _ hk hbad
    apply hk
    apply (ordinaryBadAtInfinity_add_Q_iff W (ordinaryPoint W k)).mp
    rwa [← ordinaryPoint_add_one W k]
  · intro k _ hk hbad
    apply hk
    have hstep := ordinaryPoint_add_one W (k - 1)
    rw [show k - 1 + 1 = k by ring] at hstep
    rw [hstep]
    exact (ordinaryBadAtInfinity_add_Q_iff W (ordinaryPoint W (k - 1))).mpr hbad

private theorem ordinary_num_degree [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF]
    {n : ℤ} {x y : RatFunc F}
    {hxy : (ordinaryTwist W).toAffine.Nonsingular x y}
    (hn : ordinaryPoint W n = .some x y hxy) :
    (RatFunc.denom (ordinaryPaperX x)).natDegree <
      (RatFunc.num (ordinaryPaperX x)).natDegree := by
  have hnotBad := ordinaryPoint_not_badAtInfinity W n
  have hnotLe : ¬(ordinaryPaperX x).intDegree ≤ 0 := by
    intro hdegree
    apply hnotBad
    rwa [hn]
  have hpos : 0 < (ordinaryPaperX x).intDegree := lt_of_not_ge hnotLe
  unfold RatFunc.intDegree at hpos
  omega

private theorem ordinaryD_eq_zero_iff [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF]
    (n : ℤ) :
    ordinaryD W n = 0 ↔ ordinaryPoint W n = 0 := by
  cases hp : ordinaryPoint W n with
  | zero =>
    constructor
    · exact fun _ ↦ WeierstrassCurve.Affine.Point.zero_def.symm
    · intro _
      simp [ordinaryD, hp]
  | some x y hxy =>
    have hdeg := ordinary_num_degree W hp
    constructor
    · intro hd
      simp only [ordinaryD, hp] at hd
      omega
    · exact fun hpzero ↦ (WeierstrassCurve.Affine.Point.some_ne_zero hxy hpzero).elim

private theorem ordinaryQ_ne_zero [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] :
    ordinaryQ W ≠ 0 :=
  WeierstrassCurve.Affine.Point.some_ne_zero _

private theorem ordinaryNoAdjacentZeros [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] :
    ∀ n, ordinaryD W n = 0 → ordinaryD W (n + 1) = 0 → False := by
  intro n hn hn1
  have hp := (ordinaryD_eq_zero_iff W n).mp hn
  have hp1 := (ordinaryD_eq_zero_iff W (n + 1)).mp hn1
  apply ordinaryQ_ne_zero W
  have hs := ordinaryPoint_add_one W n
  rw [hp, hp1] at hs
  simpa using hs.symm

private theorem ordinaryPaperX_doubleQ [CharP F 2]
    (W : WeierstrassCurve F) :
    ordinaryPaperX
      ((ordinaryTwist W).toAffine.addX (RatFunc.X ^ 3) (RatFunc.X ^ 3)
        ((ordinaryTwist W).toAffine.slope (RatFunc.X ^ 3)
          (RatFunc.X ^ 3) 0 0)) =
      algebraMap F[X] (RatFunc F) (X ^ 4 + C W.a₆) /
        algebraMap F[X] (RatFunc F) (X ^ 2) := by
  rw [(ordinaryTwist W).toAffine.slope_of_Y_ne rfl
    (ordinaryQ_y_ne_negY W)]
  simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY,
    ordinaryTwist, ordinaryPaperX, map_add, map_pow, RatFunc.algebraMap_X,
    RatFunc.algebraMap_C, zero_add, sub_eq_add_neg, CharTwo.neg_eq]
  field_simp [RatFunc.X_ne_zero]
  ring_nf
  simp only [CharTwo.ofNat_eq_mod, Nat.reduceMod, Nat.cast_zero,
    Nat.cast_one, mul_zero, zero_add, add_zero]
  ring

private theorem doubleQNumerator_natDegree (W : WeierstrassCurve F) :
    (X ^ 4 + C W.a₆ : F[X]).natDegree = 4 := by
  compute_degree
  norm_num

private theorem doubleQNumerator_coprime [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] :
    IsCoprime (X ^ 4 + C W.a₆ : F[X]) (X ^ 2) := by
  have hb : W.a₆ ≠ 0 := by
    have h := W.Δ'.ne_zero
    rwa [W.coe_Δ', WeierstrassCurve.Δ_of_isCharTwoJNeZeroNF_of_char_two] at h
  refine ⟨C W.a₆⁻¹, C W.a₆⁻¹ * X ^ 2, ?_⟩
  have hinv : C W.a₆⁻¹ * C W.a₆ = 1 := by
    rw [← C_mul, inv_mul_cancel₀ hb, C_1]
  have htwo : (2 : F[X]) = 0 := CharTwo.two_eq_zero
  linear_combination hinv + X ^ 4 * C W.a₆⁻¹ * htwo

private theorem charTwo_natDegree_num_div (p q : F[X]) (hq : q ≠ 0) :
    (RatFunc.num
      (algebraMap F[X] (RatFunc F) p /
        algebraMap F[X] (RatFunc F) q)).natDegree =
      (p / gcd p q).natDegree := by
  have hg : gcd p q ≠ 0 := by
    intro hzero
    exact hq ((gcd_eq_zero_iff _ _).mp hzero).2
  have hgdivq : gcd p q ∣ q := gcd_dvd_right _ _
  have hmul : gcd p q * (q / gcd p q) = q :=
    EuclideanDomain.mul_div_cancel' hg hgdivq
  have hquotient : q / gcd p q ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hmul
    exact hq hmul.symm
  rw [RatFunc.num_div, Polynomial.natDegree_C_mul]
  exact inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hquotient)

private theorem num_natDegree_div_of_isCoprime (p q : F[X])
    (hp : p ≠ 0) (hq : q ≠ 0) (hcop : IsCoprime p q) :
    (RatFunc.num
      (algebraMap F[X] (RatFunc F) p /
        algebraMap F[X] (RatFunc F) q)).natDegree = p.natDegree := by
  rw [charTwo_natDegree_num_div p q hq]
  have hgUnit : IsUnit (gcd p q) :=
    hcop.isUnit_of_dvd' (gcd_dvd_left _ _) (gcd_dvd_right _ _)
  have hg : gcd p q ≠ 0 := hgUnit.ne_zero
  have hmul : gcd p q * (p / gcd p q) = p :=
    EuclideanDomain.mul_div_cancel' hg (gcd_dvd_left _ _)
  have hquot : p / gcd p q ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hmul
    exact hp hmul.symm
  have hdegree := Polynomial.natDegree_mul hg hquot
  simpa [hmul, Polynomial.natDegree_eq_zero_of_isUnit hgUnit, zero_add] using hdegree.symm

private theorem ordinary_num_natDegree_doubleQ [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] :
    (RatFunc.num
      (algebraMap F[X] (RatFunc F) (X ^ 4 + C W.a₆) /
        algebraMap F[X] (RatFunc F) (X ^ 2))).natDegree = 4 := by
  rw [num_natDegree_div_of_isCoprime _ _
    (by
      intro hzero
      have hdegree := doubleQNumerator_natDegree W
      rw [hzero] at hdegree
      norm_num at hdegree)
    (pow_ne_zero 2 X_ne_zero) (doubleQNumerator_coprime W)]
  exact doubleQNumerator_natDegree W

lemma ordinaryD_eq_four_of_point_eq_two_Q [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF]
    {n : ℤ} (hn : ordinaryPoint W n = ordinaryQ W + ordinaryQ W) :
    ordinaryD W n = 4 := by
  have hQ : (ordinaryTwist W).toAffine.Nonsingular (RatFunc.X ^ 3) 0 :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp (ordinaryQ_equation W)
  unfold ordinaryD
  rw [hn]
  rw [show ordinaryQ W = .some (RatFunc.X ^ 3) 0 hQ from rfl]
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne
    (ordinaryQ_y_ne_negY W)]
  change
    (RatFunc.num
      (ordinaryPaperX
        ((ordinaryTwist W).toAffine.addX (RatFunc.X ^ 3) (RatFunc.X ^ 3)
          ((ordinaryTwist W).toAffine.slope (RatFunc.X ^ 3)
            (RatFunc.X ^ 3) 0 0)))).natDegree = 4
  rw [ordinaryPaperX_doubleQ W, ordinary_num_natDegree_doubleQ W]

lemma ordinaryD_eq_four_of_point_eq_neg_two_Q [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF]
    {n : ℤ} (hn : ordinaryPoint W n = -(ordinaryQ W + ordinaryQ W)) :
    ordinaryD W n = 4 := by
  have hQ : (ordinaryTwist W).toAffine.Nonsingular (RatFunc.X ^ 3) 0 :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp (ordinaryQ_equation W)
  unfold ordinaryD
  rw [hn]
  rw [show ordinaryQ W = .some (RatFunc.X ^ 3) 0 hQ from rfl]
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne
    (ordinaryQ_y_ne_negY W)]
  rw [WeierstrassCurve.Affine.Point.neg_some]
  change
    (RatFunc.num
      (ordinaryPaperX
        ((ordinaryTwist W).toAffine.addX (RatFunc.X ^ 3) (RatFunc.X ^ 3)
          ((ordinaryTwist W).toAffine.slope (RatFunc.X ^ 3)
            (RatFunc.X ^ 3) 0 0)))).natDegree = 4
  rw [ordinaryPaperX_doubleQ W, ordinary_num_natDegree_doubleQ W]

lemma ordinaryD_recurrence [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] :
    ∀ n, ordinaryD W (n - 1) + ordinaryD W (n + 1) = 2 * ordinaryD W n + 2 := by
  intro n
  cases hn : ordinaryPoint W n with
  | zero =>
      have hplus := ordinaryPoint_add_one W n
      have hminus := ordinaryPoint_sub_one W n
      rw [hn] at hplus hminus
      have hplusQ : ordinaryPoint W (n + 1) = ordinaryQ W := by
        simpa only [← WeierstrassCurve.Affine.Point.zero_def, zero_add] using hplus
      have hminusQ : ordinaryPoint W (n - 1) = -ordinaryQ W := by
        simpa only [← WeierstrassCurve.Affine.Point.zero_def, zero_sub] using hminus
      have hdPlus := ordinaryD_eq_one_of_point_eq_Q W hplusQ
      have hdMinus := ordinaryD_eq_one_of_point_eq_neg_Q W hminusQ
      have hd : ordinaryD W n = 0 := by simp [ordinaryD, hn]
      omega
  | some x y hxy =>
      cases hminusPoint : ordinaryPoint W (n - 1) with
      | zero =>
          have hsub := ordinaryPoint_sub_one W n
          rw [hn, hminusPoint] at hsub
          have hnQ : ordinaryPoint W n = ordinaryQ W := by
            have hxyQ :
                (.some x y hxy : (ordinaryTwist W).toAffine.Point) =
                  ordinaryQ W := sub_eq_zero.mp hsub.symm
            exact hn.trans hxyQ
          have hplus := ordinaryPoint_add_one W n
          rw [hnQ] at hplus
          have hd := ordinaryD_eq_one_of_point_eq_Q W hnQ
          have hdPlus := ordinaryD_eq_four_of_point_eq_two_Q W hplus
          have hdMinus : ordinaryD W (n - 1) = 0 := by
            simp [ordinaryD, hminusPoint]
          omega
      | some xMinus yMinus hMinus =>
          cases hplusPoint : ordinaryPoint W (n + 1) with
          | zero =>
              have hadd := ordinaryPoint_add_one W n
              rw [hn, hplusPoint] at hadd
              have hnNegQ : ordinaryPoint W n = -ordinaryQ W := by
                have htranslated := congrArg
                  (fun P : (ordinaryTwist W).toAffine.Point ↦ P - ordinaryQ W)
                  hadd.symm
                have hxyNegQ :
                    (.some x y hxy : (ordinaryTwist W).toAffine.Point) =
                      -ordinaryQ W := by
                  simpa only [← WeierstrassCurve.Affine.Point.zero_def,
                    zero_sub, add_sub_cancel_right] using htranslated
                exact hn.trans hxyNegQ
              have hminus := ordinaryPoint_sub_one W n
              rw [hnNegQ] at hminus
              have hminusNegTwo :
                  ordinaryPoint W (n - 1) =
                    -(ordinaryQ W + ordinaryQ W) := by
                calc
                  ordinaryPoint W (n - 1) = -ordinaryQ W - ordinaryQ W :=
                    hminus
                  _ = -(ordinaryQ W + ordinaryQ W) := by abel
              have hd := ordinaryD_eq_one_of_point_eq_neg_Q W hnNegQ
              have hdMinus :=
                ordinaryD_eq_four_of_point_eq_neg_two_Q W hminusNegTwo
              have hdPlus : ordinaryD W (n + 1) = 0 := by
                simp [ordinaryD, hplusPoint]
              omega
          | some xPlus yPlus hPlus =>
              have hplus := ordinaryPoint_add_one W n
              have hminus := ordinaryPoint_sub_one W n
              rw [hn, hplusPoint] at hplus
              rw [hn, hminusPoint] at hminus
              have hPNeQ :
                  (.some x y hxy : (ordinaryTwist W).toAffine.Point) ≠
                    ordinaryQ W := by
                intro heq
                rw [heq] at hminus
                simp at hminus
              have hPNeNegQ :
                  (.some x y hxy : (ordinaryTwist W).toAffine.Point) ≠
                    -ordinaryQ W := by
                intro heq
                rw [heq] at hplus
                simp at hplus
              have hQ : (ordinaryTwist W).toAffine.Nonsingular
                  (RatFunc.X ^ 3) 0 :=
                WeierstrassCurve.Affine.equation_iff_nonsingular.mp
                  (ordinaryQ_equation W)
              have hxQ : x ≠ RatFunc.X ^ 3 := by
                intro hx
                rcases (WeierstrassCurve.Affine.Point.X_eq_iff.mp hx) with
                  heq | heq
                · apply hPNeQ
                  rw [show ordinaryQ W = .some (RatFunc.X ^ 3) 0 hQ from rfl]
                  exact heq
                · apply hPNeNegQ
                  rw [show ordinaryQ W = .some (RatFunc.X ^ 3) 0 hQ from rfl]
                  exact heq
              have hdegree := ordinary_num_degree W hn
              have hdegreeMinus := ordinary_num_degree W hminusPoint
              have hdegreePlus := ordinary_num_degree W hplusPoint
              have hgeneric := ordinary_generic_neighbor_degree_identity W hxQ
                hplus hminus hdegree hdegreeMinus hdegreePlus
              simpa [ordinaryD, hn, hminusPoint, hplusPoint] using hgeneric

lemma ordinary_degree_computation [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF] :
    Nonempty (MathlibExt.AlgebraicGeometry.EllipticCurve.ManinDegreeData
      (Nat.card F) (Nat.card W.toAffine.Point)) := by
  exact ⟨{
    d := ordinaryD W
    zero := ordinaryD_zero W
    negOne := ordinaryD_neg_one W
    recurrence := ordinaryD_recurrence W
    noAdjacentZeros := ordinaryNoAdjacentZeros W }⟩

end
end MathlibExt.AlgebraicGeometry.EllipticCurve.ManinTwistCharTwo
