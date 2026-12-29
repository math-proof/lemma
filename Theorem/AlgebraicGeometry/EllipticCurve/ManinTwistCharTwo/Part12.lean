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
public import Def.AlgebraicGeometry.EllipticCurve.ManinTwistCharTwo.Part13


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

private theorem ratFunc_ne_zero_of_num_degree_gt {r : RatFunc F}
    (hdegree : r.denom.natDegree < r.num.natDegree) : r ≠ 0 := by
  intro hzero
  rw [hzero] at hdegree
  simp at hdegree

private theorem ordinaryNeighborFirst_natDegree
    (W : WeierstrassCurve F) {f g : F[X]} (hf : f ≠ 0)
    (hdegree : g.natDegree < f.natDegree) :
    (ordinaryNeighborFirst W f g).natDegree = 2 * f.natDegree + 2 := by
  have hXf : (X * f).natDegree = f.natDegree + 1 := by
    rw [Polynomial.natDegree_mul X_ne_zero hf, Polynomial.natDegree_X]
    omega
  have hmain : ((X * f) ^ 2).natDegree = 2 * f.natDegree + 2 := by
    rw [Polynomial.natDegree_pow, hXf]
    omega
  have hremainder : (C W.a₆ * g ^ 2).natDegree < 2 * f.natDegree + 2 := by
    calc
      (C W.a₆ * g ^ 2).natDegree ≤ (g ^ 2).natDegree :=
        Polynomial.natDegree_C_mul_le _ _
      _ = 2 * g.natDegree := Polynomial.natDegree_pow _ _
      _ < 2 * f.natDegree + 2 := by omega
  unfold ordinaryNeighborFirst
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · exact hmain
  · rwa [hmain]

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

private theorem ordinaryPaperX_Q_coordinate :
    ordinaryPaperX (RatFunc.X ^ 3 : RatFunc F) = RatFunc.X := by
  unfold ordinaryPaperX
  field_simp [RatFunc.X_ne_zero]

private theorem ordinaryPaperY_negY [CharP F 2]
    (W : WeierstrassCurve F) (x y : RatFunc F) :
    ordinaryPaperY ((ordinaryTwist W).toAffine.negY x y) =
      ordinaryPaperY y + ordinaryPaperX x := by
  simp only [WeierstrassCurve.Affine.negY, ordinaryTwist,
    sub_eq_add_neg, CharTwo.neg_eq]
  unfold ordinaryPaperY ordinaryPaperX
  field_simp [RatFunc.X_ne_zero]
  ring

private theorem ordinary_product_formula {R : Type*} [CommRing R] [CharP R 2]
    (t f g b z : R)
    (curve : z ^ 2 + t * f * g * z + t ^ 2 * f ^ 3 * g +
      b * t ^ 2 * g ^ 4 + t ^ 3 * f ^ 2 * g ^ 2 + b * f ^ 2 * g ^ 2 = 0) :
    (t * f * (t * g + f) + t * f * g + z) *
      (t * f * (t * g + f) + z) =
      (t ^ 2 * f ^ 2 + b * g ^ 2) * (t * g + f) ^ 2 := by
  have htwo : (2 : R) = 0 := CharTwo.two_eq_zero
  linear_combination curve +
    (-t * f * g ^ 3 * b + t * f ^ 2 * z + t ^ 2 * f * g * z -
      t ^ 2 * g ^ 4 * b - f ^ 2 * g ^ 2 * b) * htwo

private theorem ordinary_neighbor_plus [CharP F 2]
    (W : WeierstrassCurve F) {r s : RatFunc F}
    (heq : s ^ 2 + r * s =
      r ^ 3 + (RatFunc.X + RatFunc.C W.a₆ / RatFunc.X ^ 2) * r ^ 2 +
        RatFunc.C W.a₆)
    (hdiff : RatFunc.X + r ≠ 0) :
    (s / (r - RatFunc.X)) ^ 2 + s / (r - RatFunc.X) +
      RatFunc.C W.a₆ / RatFunc.X ^ 2 + r =
      (RatFunc.X * r * (RatFunc.X + r) + RatFunc.X * s) /
        (RatFunc.X + r) ^ 2 := by
  have hdiffEq : r - RatFunc.X = RatFunc.X + r := by
    simp only [sub_eq_add_neg, CharTwo.neg_eq, add_comm]
  have hs2 : s ^ 2 =
    r ^ 3 + (RatFunc.X + RatFunc.C W.a₆ / RatFunc.X ^ 2) * r ^ 2 +
      RatFunc.C W.a₆ + r * s := by
    calc
      s ^ 2 = (s ^ 2 + r * s) + r * s := by
        rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      _ = _ := by rw [heq]
  rw [div_pow, hs2, hdiffEq]
  field_simp [hdiff, RatFunc.X_ne_zero]
  ring_nf
  simp only [CharTwo.ofNat_eq_mod, Nat.reduceMod, Nat.cast_zero,
    Nat.cast_one, mul_zero, zero_add, add_zero]
  ring

private theorem ordinary_neighbor_minus [CharP F 2]
    (W : WeierstrassCurve F) {r s : RatFunc F}
    (heq : s ^ 2 + r * s =
      r ^ 3 + (RatFunc.X + RatFunc.C W.a₆ / RatFunc.X ^ 2) * r ^ 2 +
        RatFunc.C W.a₆)
    (hdiff : RatFunc.X + r ≠ 0) :
    ((s + r) / (r - RatFunc.X)) ^ 2 +
      (s + r) / (r - RatFunc.X) +
        RatFunc.C W.a₆ / RatFunc.X ^ 2 + r =
      (RatFunc.X * r * (RatFunc.X + r) + RatFunc.X * r + RatFunc.X * s) /
        (RatFunc.X + r) ^ 2 := by
  have hdiffEq : r - RatFunc.X = RatFunc.X + r := by
    simp only [sub_eq_add_neg, CharTwo.neg_eq, add_comm]
  have hs2 : s ^ 2 =
    r ^ 3 + (RatFunc.X + RatFunc.C W.a₆ / RatFunc.X ^ 2) * r ^ 2 +
      RatFunc.C W.a₆ + r * s := by
    calc
      s ^ 2 = (s ^ 2 + r * s) + r * s := by
        rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      _ = _ := by rw [heq]
  have hsr2 : (s + r) ^ 2 =
    r ^ 3 + (RatFunc.X + RatFunc.C W.a₆ / RatFunc.X ^ 2) * r ^ 2 +
      RatFunc.C W.a₆ + r * s + r ^ 2 := by
    calc
      (s + r) ^ 2 = s ^ 2 + r ^ 2 := by
        rw [add_sq, show (2 : RatFunc F) = 0 from CharTwo.two_eq_zero]
        ring
      _ = _ := by rw [hs2]
  rw [div_pow, hsr2, hdiffEq]
  field_simp [hdiff, RatFunc.X_ne_zero]
  ring_nf
  simp only [CharTwo.ofNat_eq_mod, Nat.reduceMod, Nat.cast_zero,
    Nat.cast_one, mul_zero, zero_add, add_zero]
  ring

private theorem ordinary_neighbor_pair_product [CharP F 2]
    (W : WeierstrassCurve F) {r s : RatFunc F}
    (heq : s ^ 2 + r * s =
      r ^ 3 + (RatFunc.X + RatFunc.C W.a₆ / RatFunc.X ^ 2) * r ^ 2 +
        RatFunc.C W.a₆)
    (hdiff : RatFunc.X + r ≠ 0) :
    ((s / (r - RatFunc.X)) ^ 2 + s / (r - RatFunc.X) +
      RatFunc.C W.a₆ / RatFunc.X ^ 2 + r) *
      (((s + r) / (r - RatFunc.X)) ^ 2 +
        (s + r) / (r - RatFunc.X) +
          RatFunc.C W.a₆ / RatFunc.X ^ 2 + r) =
      (RatFunc.X ^ 2 * r ^ 2 + RatFunc.C W.a₆) /
        (RatFunc.X + r) ^ 2 := by
  rw [ordinary_neighbor_plus W heq hdiff,
    ordinary_neighbor_minus W heq hdiff]
  have heq' := heq
  field_simp [RatFunc.X_ne_zero] at heq'
  have heq'' :
    s * r * RatFunc.X ^ 2 + s ^ 2 * RatFunc.X ^ 2 =
      r ^ 2 * RatFunc.X ^ 3 + r ^ 2 * RatFunc.C W.a₆ +
        r ^ 3 * RatFunc.X ^ 2 + RatFunc.X ^ 2 * RatFunc.C W.a₆ := by
    calc
      _ = s * (s + r) * RatFunc.X ^ 2 := by ring
      _ = r ^ 2 *
        (r * RatFunc.X ^ 2 + (RatFunc.X ^ 3 + RatFunc.C W.a₆)) +
          RatFunc.X ^ 2 * RatFunc.C W.a₆ := heq'
      _ = _ := by ring
  have hcurve :
    (RatFunc.X * s) ^ 2 + RatFunc.X * r * (RatFunc.X * s) +
      RatFunc.X ^ 2 * r ^ 3 + RatFunc.C W.a₆ * RatFunc.X ^ 2 +
        RatFunc.X ^ 3 * r ^ 2 + RatFunc.C W.a₆ * r ^ 2 = 0 := by
    calc
      _ = (s * r * RatFunc.X ^ 2 + s ^ 2 * RatFunc.X ^ 2) +
        (r ^ 2 * RatFunc.X ^ 3 + r ^ 2 * RatFunc.C W.a₆ +
          r ^ 3 * RatFunc.X ^ 2 + RatFunc.X ^ 2 * RatFunc.C W.a₆) := by
          ring
      _ = (r ^ 2 * RatFunc.X ^ 3 + r ^ 2 * RatFunc.C W.a₆ +
        r ^ 3 * RatFunc.X ^ 2 + RatFunc.X ^ 2 * RatFunc.C W.a₆) +
        (r ^ 2 * RatFunc.X ^ 3 + r ^ 2 * RatFunc.C W.a₆ +
          r ^ 3 * RatFunc.X ^ 2 + RatFunc.X ^ 2 * RatFunc.C W.a₆) := by
            rw [heq'']
      _ = 0 := CharTwo.add_self_eq_zero _
  have hcurve' :
    (RatFunc.X * s) ^ 2 + RatFunc.X * r * 1 * (RatFunc.X * s) +
      RatFunc.X ^ 2 * r ^ 3 * 1 +
        RatFunc.C W.a₆ * RatFunc.X ^ 2 * 1 ^ 4 +
          RatFunc.X ^ 3 * r ^ 2 * 1 ^ 2 +
            RatFunc.C W.a₆ * r ^ 2 * 1 ^ 2 = 0 := by
    simpa using hcurve
  have hformula := ordinary_product_formula RatFunc.X r 1
    (RatFunc.C W.a₆) (RatFunc.X * s) hcurve'
  field_simp [hdiff]
  linear_combination hformula

private theorem ordinary_neighbor_pair_sum [CharP F 2]
    (W : WeierstrassCurve F) {r s : RatFunc F}
    (hdiff : RatFunc.X + r ≠ 0) :
    ((s / (r - RatFunc.X)) ^ 2 + s / (r - RatFunc.X) +
      RatFunc.C W.a₆ / RatFunc.X ^ 2 + r) +
      (((s + r) / (r - RatFunc.X)) ^ 2 +
        (s + r) / (r - RatFunc.X) +
          RatFunc.C W.a₆ / RatFunc.X ^ 2 + r) =
      RatFunc.X * r / (RatFunc.X + r) ^ 2 := by
  have hdiff' : r - RatFunc.X ≠ 0 := by
    simpa only [sub_eq_add_neg, CharTwo.neg_eq, add_comm] using hdiff
  field_simp [hdiff, hdiff', RatFunc.X_ne_zero]
  ring_nf
  simp only [CharTwo.ofNat_eq_mod, Nat.reduceMod, Nat.cast_zero,
    Nat.cast_one, CharTwo.neg_eq, sub_eq_add_neg, mul_zero, zero_add, add_zero]
  ring

private theorem ordinaryNeighbor_primitive [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF]
    {f g : F[X]} (hfg : IsCoprime f g) (hden : X * g + f ≠ 0) :
    PrimitiveTriple (ordinaryNeighborFirst W f g)
      (ordinaryNeighborSecond f g) (neighborDenominator f g) := by
  have hb : W.a₆ ≠ 0 := by
    have h := W.Δ'.ne_zero
    rwa [W.coe_Δ', WeierstrassCurve.Δ_of_isCharTwoJNeZeroNF_of_char_two] at h
  apply primitiveTriple_of_no_common_irreducible
    (pow_ne_zero 2 hden)
  intro p hp hpFirst hpSecond hpDen
  have hprime := hp.prime
  have hpD : p ∣ X * g + f := hprime.dvd_of_dvd_pow hpDen
  have forceG (hpMain : p ∣ (X * f) ^ 2) : p ∣ g := by
    have hpRest : p ∣ C W.a₆ * g ^ 2 := by
      have hdifference := hpFirst.sub hpMain
      convert hdifference using 1
      unfold ordinaryNeighborFirst
      ring
    obtain hpC | hpg := hprime.dvd_mul.mp hpRest
    · have hCunit : IsUnit (C W.a₆) :=
        Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hb)
      exact (hprime.not_dvd_one
        (hpC.trans (isUnit_iff_dvd_one.mp hCunit))).elim
    · exact hprime.dvd_of_dvd_pow hpg
  have commonDvd (hpf : p ∣ f) (hpg : p ∣ g) : False :=
    hp.not_isUnit (hfg.isUnit_of_dvd' hpf hpg)
  obtain hpXf | hpg := hprime.dvd_mul.mp hpSecond
  · rcases hprime.dvd_mul.mp hpXf with hpX | hpf
    · have hpMain : p ∣ (X * f) ^ 2 := by
        simpa [pow_two] using (hpX.mul_right f).mul_right (X * f)
      have hpg := forceG hpMain
      have hpf : p ∣ f := by
        have hdifference := hpD.sub (hpX.mul_right g)
        convert hdifference using 1
        ring
      exact commonDvd hpf hpg
    · have hpMain : p ∣ (X * f) ^ 2 := by
        simpa [pow_two] using hpXf.mul_right (X * f)
      exact commonDvd hpf (forceG hpMain)
  · have hpf : p ∣ f := by
      have hdifference := hpD.sub (hpg.mul_left X)
      convert hdifference using 1
      ring
    exact commonDvd hpf hpg

private theorem ordinaryNeighborFirst_ratio (W : WeierstrassCurve F)
    (r : RatFunc F) :
    algebraMap F[X] (RatFunc F) (ordinaryNeighborFirst W r.num r.denom) /
      algebraMap F[X] (RatFunc F) (neighborDenominator r.num r.denom) =
      (RatFunc.X ^ 2 * r ^ 2 + RatFunc.C W.a₆) /
        (RatFunc.X + r) ^ 2 := by
  simp only [ordinaryNeighborFirst, neighborDenominator, map_add, map_mul,
    map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  let d := algebraMap F[X] (RatFunc F) r.denom
  have hd : d ≠ 0 := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero r)
  have hnum : algebraMap F[X] (RatFunc F) r.num = r * d := by
    exact (div_eq_iff hd).mp (RatFunc.num_div_denom r)
  change
    ((RatFunc.X * algebraMap F[X] (RatFunc F) r.num) ^ 2 +
      RatFunc.C W.a₆ * d ^ 2) /
      (RatFunc.X * d + algebraMap F[X] (RatFunc F) r.num) ^ 2 = _
  rw [hnum]
  rw [show (RatFunc.X * (r * d)) ^ 2 + RatFunc.C W.a₆ * d ^ 2 =
    d ^ 2 * (RatFunc.X ^ 2 * r ^ 2 + RatFunc.C W.a₆) by ring]
  rw [show (RatFunc.X * d + r * d) ^ 2 =
    d ^ 2 * (RatFunc.X + r) ^ 2 by ring]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hd)

private theorem ordinaryNeighborSecond_ratio (r : RatFunc F) :
    algebraMap F[X] (RatFunc F) (ordinaryNeighborSecond r.num r.denom) /
      algebraMap F[X] (RatFunc F) (neighborDenominator r.num r.denom) =
      RatFunc.X * r / (RatFunc.X + r) ^ 2 := by
  simp only [ordinaryNeighborSecond, neighborDenominator, map_add, map_mul,
    map_pow, RatFunc.algebraMap_X]
  let d := algebraMap F[X] (RatFunc F) r.denom
  have hd : d ≠ 0 := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero r)
  have hnum : algebraMap F[X] (RatFunc F) r.num = r * d := by
    exact (div_eq_iff hd).mp (RatFunc.num_div_denom r)
  change
    RatFunc.X * algebraMap F[X] (RatFunc F) r.num * d /
      (RatFunc.X * d + algebraMap F[X] (RatFunc F) r.num) ^ 2 = _
  rw [hnum]
  rw [show RatFunc.X * (r * d) * d = d ^ 2 * (RatFunc.X * r) by ring]
  rw [show (RatFunc.X * d + r * d) ^ 2 =
    d ^ 2 * (RatFunc.X + r) ^ 2 by ring]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hd)

private theorem neighborPolynomial_ne_zero (r : RatFunc F)
    (hdiff : RatFunc.X + r ≠ 0) : X * r.denom + r.num ≠ 0 := by
  intro hzero
  have hden : algebraMap F[X] (RatFunc F) r.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero r)
  have hnum : algebraMap F[X] (RatFunc F) r.num =
    r * algebraMap F[X] (RatFunc F) r.denom :=
    (div_eq_iff hden).mp (RatFunc.num_div_denom r)
  have hmap := congrArg (algebraMap F[X] (RatFunc F)) hzero
  simp only [map_add, map_mul, RatFunc.algebraMap_X, map_zero] at hmap
  rw [hnum] at hmap
  apply hdiff
  exact (mul_eq_zero.mp (show
    (RatFunc.X + r) * algebraMap F[X] (RatFunc F) r.denom = 0 by
      linear_combination hmap)).resolve_right hden

lemma ordinary_generic_neighbor_degree_identity [CharP F 2]
    (W : WeierstrassCurve F) [W.IsCharTwoJNeZeroNF] [W.IsElliptic]
    {x y xMinus yMinus xPlus yPlus : RatFunc F}
    {hxy : (ordinaryTwist W).toAffine.Nonsingular x y}
    {hMinus : (ordinaryTwist W).toAffine.Nonsingular xMinus yMinus}
    {hPlus : (ordinaryTwist W).toAffine.Nonsingular xPlus yPlus}
    (hxQ : x ≠ RatFunc.X ^ 3)
    (hplus : .some xPlus yPlus hPlus =
      (.some x y hxy : (ordinaryTwist W).toAffine.Point) + ordinaryQ W)
    (hminus : .some xMinus yMinus hMinus =
      (.some x y hxy : (ordinaryTwist W).toAffine.Point) - ordinaryQ W)
    (hdegree : (ordinaryPaperX x).denom.natDegree <
      (ordinaryPaperX x).num.natDegree)
    (hdegreeMinus : (ordinaryPaperX xMinus).denom.natDegree <
      (ordinaryPaperX xMinus).num.natDegree)
    (hdegreePlus : (ordinaryPaperX xPlus).denom.natDegree <
      (ordinaryPaperX xPlus).num.natDegree) :
    (ordinaryPaperX xMinus).num.natDegree +
        (ordinaryPaperX xPlus).num.natDegree =
      2 * (ordinaryPaperX x).num.natDegree + 2 := by
  have hQ : (ordinaryTwist W).toAffine.Nonsingular (RatFunc.X ^ 3) 0 :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp (ordinaryQ_equation W)
  have hadd := WeierstrassCurve.Affine.Point.add_of_X_ne
    (W := (ordinaryTwist W).toAffine) hxQ (h₁ := hxy) (h₂ := hQ)
  have hplusEq := hplus.trans hadd
  simp only [WeierstrassCurve.Affine.Point.some.injEq] at hplusEq
  have hxPlus : xPlus =
      (ordinaryTwist W).toAffine.addX x (RatFunc.X ^ 3)
        ((ordinaryTwist W).toAffine.slope x (RatFunc.X ^ 3) y 0) :=
    hplusEq.1
  have hneg : (ordinaryTwist W).toAffine.Nonsingular x
      ((ordinaryTwist W).toAffine.negY x y) :=
    ((ordinaryTwist W).toAffine.nonsingular_neg x y).mpr hxy
  have haddNeg := WeierstrassCurve.Affine.Point.add_of_X_ne
    (W := (ordinaryTwist W).toAffine) hxQ (h₁ := hneg) (h₂ := hQ)
  have hminusEq := hminus
  rw [show (.some x y hxy : (ordinaryTwist W).toAffine.Point) - ordinaryQ W =
    -(-(.some x y hxy : (ordinaryTwist W).toAffine.Point) + ordinaryQ W) by
      abel] at hminusEq
  rw [show ordinaryQ W = .some (RatFunc.X ^ 3) 0 hQ from rfl] at hminusEq
  rw [WeierstrassCurve.Affine.Point.neg_some, haddNeg,
    WeierstrassCurve.Affine.Point.neg_some] at hminusEq
  simp only [WeierstrassCurve.Affine.Point.some.injEq] at hminusEq
  have hxMinus : xMinus =
      (ordinaryTwist W).toAffine.addX x (RatFunc.X ^ 3)
        ((ordinaryTwist W).toAffine.slope x (RatFunc.X ^ 3)
          ((ordinaryTwist W).toAffine.negY x y) 0) := hminusEq.1
  have hrPlus : ordinaryPaperX xPlus =
      (ordinaryPaperY y / (ordinaryPaperX x - RatFunc.X)) ^ 2 +
        ordinaryPaperY y / (ordinaryPaperX x - RatFunc.X) +
          RatFunc.C W.a₆ / RatFunc.X ^ 2 + ordinaryPaperX x := by
    rw [hxPlus]
    exact ordinaryPaperX_addX_Q_eq W hxQ
  have hrMinus : ordinaryPaperX xMinus =
      ((ordinaryPaperY y + ordinaryPaperX x) /
          (ordinaryPaperX x - RatFunc.X)) ^ 2 +
        (ordinaryPaperY y + ordinaryPaperX x) /
          (ordinaryPaperX x - RatFunc.X) +
            RatFunc.C W.a₆ / RatFunc.X ^ 2 + ordinaryPaperX x := by
    rw [hxMinus, ordinaryPaperX_addX_Q_eq W hxQ,
      ordinaryPaperY_negY W]
  have heq := ordinary_paper_coordinates_equation W hxy
  have hdiff : RatFunc.X + ordinaryPaperX x ≠ 0 := by
    intro hzero
    apply hxQ
    have hr : ordinaryPaperX x = RatFunc.X := by
      simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_right hzero
    unfold ordinaryPaperX at hr
    calc
      x = RatFunc.X * RatFunc.X ^ 2 :=
        (div_eq_iff (pow_ne_zero 2 RatFunc.X_ne_zero)).mp hr
      _ = RatFunc.X ^ 3 := by ring
  have hpairProd := ordinary_neighbor_pair_product W heq hdiff
  have hpairSum := ordinary_neighbor_pair_sum W
    (s := ordinaryPaperY y) hdiff
  rw [← hrPlus, ← hrMinus] at hpairProd hpairSum
  have hprod :
      algebraMap F[X] (RatFunc F)
          (ordinaryNeighborFirst W (ordinaryPaperX x).num
            (ordinaryPaperX x).denom) /
        algebraMap F[X] (RatFunc F)
          (neighborDenominator (ordinaryPaperX x).num
            (ordinaryPaperX x).denom) =
        ordinaryPaperX xMinus * ordinaryPaperX xPlus := by
    rw [ordinaryNeighborFirst_ratio]
    calc
      _ = ordinaryPaperX xPlus * ordinaryPaperX xMinus := hpairProd.symm
      _ = ordinaryPaperX xMinus * ordinaryPaperX xPlus := by ring
  have hsum :
      algebraMap F[X] (RatFunc F)
          (ordinaryNeighborSecond (ordinaryPaperX x).num
            (ordinaryPaperX x).denom) /
        algebraMap F[X] (RatFunc F)
          (neighborDenominator (ordinaryPaperX x).num
            (ordinaryPaperX x).denom) =
        ordinaryPaperX xMinus + ordinaryPaperX xPlus := by
    rw [ordinaryNeighborSecond_ratio]
    calc
      _ = ordinaryPaperX xPlus + ordinaryPaperX xMinus := hpairSum.symm
      _ = ordinaryPaperX xMinus + ordinaryPaperX xPlus := by ring
  have hpoly : X * (ordinaryPaperX x).denom + (ordinaryPaperX x).num ≠ 0 :=
    neighborPolynomial_ne_zero _ hdiff
  have hprimitive := ordinaryNeighbor_primitive W
    (RatFunc.isCoprime_num_denom (ordinaryPaperX x)) hpoly
  have hout : neighborDenominator (ordinaryPaperX x).num
      (ordinaryPaperX x).denom ≠ 0 := pow_ne_zero 2 hpoly
  have hprojective := projective_first_natDegree hprimitive hout
    (ratFunc_ne_zero_of_num_degree_gt hdegreeMinus)
    (ratFunc_ne_zero_of_num_degree_gt hdegreePlus) hprod hsum
  have hcenter := ordinaryNeighborFirst_natDegree W
    (RatFunc.num_ne_zero (ratFunc_ne_zero_of_num_degree_gt hdegree)) hdegree
  omega

lemma ordinaryD_eq_one_of_point_eq_Q [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF]
    {n : ℤ} (hn : ordinaryPoint W n = ordinaryQ W) : ordinaryD W n = 1 := by
  have hQ : (ordinaryTwist W).toAffine.Nonsingular (RatFunc.X ^ 3) 0 :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp (ordinaryQ_equation W)
  unfold ordinaryD
  rw [hn]
  change (RatFunc.num (ordinaryPaperX (RatFunc.X ^ 3))).natDegree = 1
  rw [ordinaryPaperX_Q_coordinate]
  change (RatFunc.num (algebraMap F[X] (RatFunc F) X)).natDegree = 1
  rw [RatFunc.num_algebraMap, Polynomial.natDegree_X]

lemma ordinaryD_eq_one_of_point_eq_neg_Q [Finite F] [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharTwoJNeZeroNF]
    {n : ℤ} (hn : ordinaryPoint W n = -ordinaryQ W) : ordinaryD W n = 1 := by
  have hQ : (ordinaryTwist W).toAffine.Nonsingular (RatFunc.X ^ 3) 0 :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp (ordinaryQ_equation W)
  unfold ordinaryD
  rw [hn]
  rw [show ordinaryQ W = .some (RatFunc.X ^ 3) 0 hQ from rfl]
  rw [WeierstrassCurve.Affine.Point.neg_some]
  change (RatFunc.num (ordinaryPaperX (RatFunc.X ^ 3))).natDegree = 1
  rw [ordinaryPaperX_Q_coordinate]
  change (RatFunc.num (algebraMap F[X] (RatFunc F) X)).natDegree = 1
  rw [RatFunc.num_algebraMap, Polynomial.natDegree_X]

end
end MathlibExt.AlgebraicGeometry.EllipticCurve.ManinTwistCharTwo
