/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/PadicElliptic.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Monotone.Basic
public import Def.v1.Atlas.ArithmeticGeometry.code.PadicElliptic

public section

noncomputable section

open scoped Padic


attribute [local instance] Classical.dec

namespace PadicElliptic

variable {p : ℕ} [hp : Fact (Nat.Prime p)]

/-- The $p$-adic valuation on $\mathbb{Q}_p$ is invariant under negation: $v_p(-y) = v_p(y)$. -/
lemma padic_valuation_neg (y : ℚ_[p]) : (-y).valuation = y.valuation := by
  by_cases hy : y = 0
  · simp [hy]
  · have hny : -y ≠ 0 := neg_ne_zero.mpr hy
    have hnorm : ‖(-y)‖ = ‖y‖ := norm_neg y
    rw [Padic.norm_eq_zpow_neg_valuation hny, Padic.norm_eq_zpow_neg_valuation hy] at hnorm
    have hp1 : (1 : ℝ) < p := by exact_mod_cast Nat.Prime.one_lt hp.out
    have hp_pos : (0 : ℝ) < p := lt_trans zero_lt_one hp1
    have hp_ne_one : (p : ℝ) ≠ 1 := ne_of_gt hp1
    have := zpow_right_injective₀ hp_pos hp_ne_one hnorm
    linarith

/-- Secant case: when $x_1 \ne x_2$, adding two points $P, Q \in E_n(\mathbb{Q}_p)$ stays in
$E_n(\mathbb{Q}_p)$. Axiomatized for now. -/
theorem addition_secant_case {p : ℕ} [hp : Fact (Nat.Prime p)]
    (W : WeierstrassCurve ℚ)
    (ha1 : W.a₁ = 0) (ha2 : W.a₂ = 0) (ha3 : W.a₃ = 0) (n : ℕ)
    {x₁ x₂ y₁ y₂ : ℚ_[p]}
    (h₁ : (W.baseChange ℚ_[p]).toAffine.Nonsingular x₁ y₁)
    (h₂ : (W.baseChange ℚ_[p]).toAffine.Nonsingular x₂ y₂)
    (hx : x₁ ≠ x₂)
    (hP : y₁ ≠ 0 ∧ (n : ℤ) ≤ Padic.valuation x₁ - Padic.valuation y₁)
    (hQ : y₂ ≠ 0 ∧ (n : ℤ) ≤ Padic.valuation x₂ - Padic.valuation y₂) :
    (W.baseChange ℚ_[p]).toAffine.addY x₁ x₂ y₁
      ((W.baseChange ℚ_[p]).toAffine.slope x₁ x₂ y₁ y₂) ≠ 0 ∧
    (n : ℤ) ≤
      Padic.valuation ((W.baseChange ℚ_[p]).toAffine.addX x₁ x₂
        ((W.baseChange ℚ_[p]).toAffine.slope x₁ x₂ y₁ y₂)) -
      Padic.valuation ((W.baseChange ℚ_[p]).toAffine.addY x₁ x₂ y₁
        ((W.baseChange ℚ_[p]).toAffine.slope x₁ x₂ y₁ y₂)) := by sorry


/-- Tangent case: when $x_1 = x_2$ but $y_1 \ne -y_2$, doubling-type addition still preserves
$E_n(\mathbb{Q}_p)$. Axiomatized for now. -/
theorem addition_tangent_case {p : ℕ} [hp : Fact (Nat.Prime p)]
    (W : WeierstrassCurve ℚ)
    (ha1 : W.a₁ = 0) (ha2 : W.a₂ = 0) (ha3 : W.a₃ = 0) (n : ℕ)
    {x₁ x₂ y₁ y₂ : ℚ_[p]}
    (h₁ : (W.baseChange ℚ_[p]).toAffine.Nonsingular x₁ y₁)
    (h₂ : (W.baseChange ℚ_[p]).toAffine.Nonsingular x₂ y₂)
    (hx : x₁ = x₂)
    (hy : y₁ ≠ (W.baseChange ℚ_[p]).toAffine.negY x₂ y₂)
    (hP : y₁ ≠ 0 ∧ (n : ℤ) ≤ Padic.valuation x₁ - Padic.valuation y₁)
    (hQ : y₂ ≠ 0 ∧ (n : ℤ) ≤ Padic.valuation x₂ - Padic.valuation y₂) :
    (W.baseChange ℚ_[p]).toAffine.addY x₁ x₂ y₁
      ((W.baseChange ℚ_[p]).toAffine.slope x₁ x₂ y₁ y₂) ≠ 0 ∧
    (n : ℤ) ≤
      Padic.valuation ((W.baseChange ℚ_[p]).toAffine.addX x₁ x₂
        ((W.baseChange ℚ_[p]).toAffine.slope x₁ x₂ y₁ y₂)) -
      Padic.valuation ((W.baseChange ℚ_[p]).toAffine.addY x₁ x₂ y₁
        ((W.baseChange ℚ_[p]).toAffine.slope x₁ x₂ y₁ y₂)) := by sorry

/-- Combined statement (secant + tangent): the explicit addition formula on the Weierstrass curve
preserves the $p$-adic filtration; established by case analysis on whether $x_1 = x_2$. -/
theorem addition_formula_preserves_valuation_ax {p : ℕ} [hp : Fact (Nat.Prime p)]
    (W : WeierstrassCurve ℚ)
    (ha1 : W.a₁ = 0) (ha2 : W.a₂ = 0) (ha3 : W.a₃ = 0) (n : ℕ)
    {x₁ x₂ y₁ y₂ : ℚ_[p]}
    (h₁ : (W.baseChange ℚ_[p]).toAffine.Nonsingular x₁ y₁)
    (h₂ : (W.baseChange ℚ_[p]).toAffine.Nonsingular x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (W.baseChange ℚ_[p]).toAffine.negY x₂ y₂))
    (hP : y₁ ≠ 0 ∧ (n : ℤ) ≤ Padic.valuation x₁ - Padic.valuation y₁)
    (hQ : y₂ ≠ 0 ∧ (n : ℤ) ≤ Padic.valuation x₂ - Padic.valuation y₂) :
    (W.baseChange ℚ_[p]).toAffine.addY x₁ x₂ y₁
      ((W.baseChange ℚ_[p]).toAffine.slope x₁ x₂ y₁ y₂) ≠ 0 ∧
    (n : ℤ) ≤
      Padic.valuation ((W.baseChange ℚ_[p]).toAffine.addX x₁ x₂
        ((W.baseChange ℚ_[p]).toAffine.slope x₁ x₂ y₁ y₂)) -
      Padic.valuation ((W.baseChange ℚ_[p]).toAffine.addY x₁ x₂ y₁
        ((W.baseChange ℚ_[p]).toAffine.slope x₁ x₂ y₁ y₂)) := by
  by_cases hx : x₁ = x₂
  ·
    have hy : y₁ ≠ (W.baseChange ℚ_[p]).toAffine.negY x₂ y₂ :=
      fun h => hxy ⟨hx, h⟩
    exact addition_tangent_case W ha1 ha2 ha3 n h₁ h₂ hx hy hP hQ
  ·
    exact addition_secant_case W ha1 ha2 ha3 n h₁ h₂ hx hP hQ

/-- Re-statement using `let` for readability: the addition formula preserves the $p$-adic
filtration. -/
theorem addition_formula_preserves_valuation (W : WeierstrassCurve ℚ)
    (ha1 : W.a₁ = 0) (ha2 : W.a₂ = 0) (ha3 : W.a₃ = 0) (n : ℕ)
    {x₁ x₂ y₁ y₂ : ℚ_[p]}
    (h₁ : (W.baseChange ℚ_[p]).toAffine.Nonsingular x₁ y₁)
    (h₂ : (W.baseChange ℚ_[p]).toAffine.Nonsingular x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (W.baseChange ℚ_[p]).toAffine.negY x₂ y₂))
    (hP : y₁ ≠ 0 ∧ (n : ℤ) ≤ Padic.valuation x₁ - Padic.valuation y₁)
    (hQ : y₂ ≠ 0 ∧ (n : ℤ) ≤ Padic.valuation x₂ - Padic.valuation y₂) :
    let W' := (W.baseChange ℚ_[p]).toAffine
    let ℓ := W'.slope x₁ x₂ y₁ y₂
    W'.addY x₁ x₂ y₁ ℓ ≠ 0 ∧
      (n : ℤ) ≤ Padic.valuation (W'.addX x₁ x₂ ℓ) -
        Padic.valuation (W'.addY x₁ x₂ y₁ ℓ) :=
  addition_formula_preserves_valuation_ax W ha1 ha2 ha3 n h₁ h₂ hxy hP hQ
end PadicElliptic
end
