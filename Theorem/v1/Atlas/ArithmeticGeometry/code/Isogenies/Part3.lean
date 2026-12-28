module
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.GroupTheory.Torsion
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.FieldTheory.Separable
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Def.v1.Atlas.ArithmeticGeometry.code.EllipticCurves.Part7
public import Theorem.Scheme.Atlas.v1.ArithmeticGeometry.code.EllipticCurves
public import Theorem.Scheme.Atlas.v1.ArithmeticGeometry.code.PadicElliptic
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Theorem.v1.Atlas.ArithmeticGeometry.code.PadicElliptic
public import Theorem.Scheme.Atlas.v1.ArithmeticGeometry.code.WeierstrassValBound
public import Theorem.v1.Atlas.ArithmeticGeometry.code.Isogenies.Part2
public import Structure.PadicFiltration.FunctionNatAddSubgroupPointToAffineBaseChange_Getℚ.AntitoneGroup.All_IffIn_Group_PadicFiltrationMem.EqGroup0.EqA₁_0.EqA₂_0.EqA₃_0
open WeierstrassCurve
open scoped Classical


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/Isogenies.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace EllipticCurveIsogeny

variable {F : Type*} [Field F] [DecidableEq F] {W₁ W₂ : WeierstrassCurve F}
    [W₁.IsElliptic] [W₂.IsElliptic]

end EllipticCurveIsogeny

namespace EllipticCurveIsogeny

variable {F : Type*} [Field F] [DecidableEq F] {W₁ W₂ : WeierstrassCurve F}
    [W₁.IsElliptic] [W₂.IsElliptic]

end EllipticCurveIsogeny

namespace EllipticCurveIsogeny

variable {F : Type*} [Field F] [DecidableEq F] {W₁ W₂ : WeierstrassCurve F}
    [W₁.IsElliptic] [W₂.IsElliptic]

end EllipticCurveIsogeny

/-- The $p$-adic valuation is invariant under negation: $v_p(-x) = v_p(x)$. -/
lemma padic_valuation_neg {p : ℕ} [Fact (Nat.Prime p)] (x : ℚ_[p]) (hx : x ≠ 0) :
    Padic.valuation (-x) = Padic.valuation x := by
  have hx' : -x ≠ 0 := neg_ne_zero.mpr hx
  have h1 := Padic.norm_eq_zpow_neg_valuation hx
  have h2 := Padic.norm_eq_zpow_neg_valuation hx'
  rw [norm_neg] at h2
  have hp : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).one_lt
  exact neg_injective ((zpow_right_strictMono₀ hp).injective (h2.symm.trans h1))


/-- The $n$-th level $E_n$ of the $p$-adic filtration is closed under addition:
if $P, Q \in E_n$ then $P + Q \in E_n$. -/
theorem PadicFiltrationMem.add_mem {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0)
    {p : ℕ} [Fact (Nat.Prime p)] {n : ℕ}
    {P Q : (W.baseChange ℚ_[p]).toAffine.Point}
    (hP : PadicFiltrationMem W p n P) (hQ : PadicFiltrationMem W p n Q) :
    PadicFiltrationMem W p n (P + Q) := by

  rcases Nat.eq_zero_or_pos n with rfl | hn
  ·
    match P + Q with
    | .zero => trivial
    | .some _ _ _ => exact Or.inl rfl
  ·
    match P, Q with
    | .zero, _ =>

      exact hQ
    | _, .zero =>

      convert hP using 1
      exact add_zero _
    | .some x₁ y₁ h₁, .some x₂ y₂ h₂ =>


      simp only [PadicFiltrationMem] at hP hQ
      have hP' : y₁ ≠ 0 ∧ (n : ℤ) ≤ Padic.valuation x₁ - Padic.valuation y₁ := by
        rcases hP with rfl | h
        · omega
        · exact h
      have hQ' : y₂ ≠ 0 ∧ (n : ℤ) ≤ Padic.valuation x₂ - Padic.valuation y₂ := by
        rcases hQ with rfl | h
        · omega
        · exact h

      by_cases hxy : x₁ = x₂ ∧ y₁ = (W.baseChange ℚ_[p]).toAffine.negY x₂ y₂
      ·
        rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxy.1 hxy.2]
        trivial
      ·
        rw [WeierstrassCurve.Affine.Point.add_some hxy]
        simp only [PadicFiltrationMem]
        right


        exact PadicElliptic.addition_formula_preserves_valuation W ha₁ ha₂ ha₃ n h₁ h₂ hxy hP' hQ'

/-- The $n$-th level $E_n$ of the $p$-adic filtration is closed under negation:
if $P \in E_n$ then $-P \in E_n$. -/
theorem PadicFiltrationMem.neg_mem {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (ha₁ : W.a₁ = 0) (ha₃ : W.a₃ = 0)
    {p : ℕ} [Fact (Nat.Prime p)] {n : ℕ}
    {P : (W.baseChange ℚ_[p]).toAffine.Point}
    (hP : PadicFiltrationMem W p n P) :
    PadicFiltrationMem W p n (-P) := by
  match P with
  | .zero => trivial
  | .some x y hxy =>
    show n = 0 ∨ ((W.baseChange ℚ_[p]).toAffine.negY x y ≠ 0 ∧
      (n : ℤ) ≤ Padic.valuation x - Padic.valuation ((W.baseChange ℚ_[p]).toAffine.negY x y))
    have ha₁' : (W.baseChange ℚ_[p]).toAffine.a₁ = 0 := by
      simp [WeierstrassCurve.toAffine, WeierstrassCurve.baseChange, ha₁]
    have ha₃' : (W.baseChange ℚ_[p]).toAffine.a₃ = 0 := by
      simp [WeierstrassCurve.toAffine, WeierstrassCurve.baseChange, ha₃]
    have hneq : (W.baseChange ℚ_[p]).toAffine.negY x y = -y := by
      simp only [WeierstrassCurve.Affine.negY, ha₁', ha₃', zero_mul, sub_zero]
    rw [hneq]
    simp only [PadicFiltrationMem] at hP
    rcases hP with rfl | ⟨hy, hv⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨neg_ne_zero.mpr hy, by rw [padic_valuation_neg y hy]; exact hv⟩

