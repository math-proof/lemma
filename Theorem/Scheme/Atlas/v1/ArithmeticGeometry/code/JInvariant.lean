module
import all Def.v1.Atlas.ArithmeticGeometry.code.JInvariant
import all Def.v1.Atlas.ArithmeticGeometry.code.JInvariant.Part2
import all Def.v1.Atlas.ArithmeticGeometry.code.JInvariant.Part3
import all Lemma.Scheme.Atlas.v1.ArithmeticGeometry.code.TateShafarevich
public import Mathlib
public import Def.v1.Atlas.ArithmeticGeometry.code.JInvariant.Part3
public section

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

noncomputable section

universe u

open WeierstrassCurve shortWeierstrassCurve

namespace shortWeierstrassCurve

variable {R : Type*} [CommRing R] (a₄ a₆ : R)

/-- For a short Weierstrass curve, the auxiliary invariant $c_4 = -48 a_4$. -/
lemma c₄_eq : (shortWeierstrassCurve a₄ a₆).c₄ = -48 * a₄ := by
  simp only [shortWeierstrassCurve, c₄, b₂, b₄]; ring

/-- For a short Weierstrass curve, the auxiliary invariant $c_6 = -864 a_6$. -/
lemma c₆_eq : (shortWeierstrassCurve a₄ a₆).c₆ = -864 * a₆ := by
  simp only [shortWeierstrassCurve, c₆, b₂, b₄, b₆]; ring

/-- The discriminant of the short Weierstrass curve:
$\Delta = -16(4 a_4^3 + 27 a_6^2)$. -/
lemma Δ_eq : (shortWeierstrassCurve a₄ a₆).Δ = -16 * (4 * a₄ ^ 3 + 27 * a₆ ^ 2) := by
  simp only [shortWeierstrassCurve, Δ, b₂, b₄, b₆, b₈]; ring

end shortWeierstrassCurve

/-- The defining relation $j \cdot \Delta = c_4^3$ for the $j$-invariant of an
elliptic Weierstrass curve. -/
lemma WeierstrassCurve.j_mul_Δ_eq_c₄_cube {R : Type*} [CommRing R]
    (W : WeierstrassCurve R) [W.IsElliptic] :
    W.j * W.Δ = W.c₄ ^ 3 := by
  simp only [j]
  have h : (↑W.Δ'⁻¹ : R) * W.Δ = 1 := Units.inv_mul W.Δ'
  calc ↑W.Δ'⁻¹ * W.c₄ ^ 3 * W.Δ
      = W.c₄ ^ 3 * (↑W.Δ'⁻¹ * W.Δ) := by ring
    _ = W.c₄ ^ 3 * 1 := by rw [h]
    _ = W.c₄ ^ 3 := mul_one _

section JInvariantFormula

variable {F : Type*} [Field F]

/-- Over a field, if the short Weierstrass curve $y^2 = x^3 + a_4 x + a_6$ is
elliptic, then $16 \neq 0$ (i.e. the characteristic is not $2$). -/
lemma shortWeierstrassCurve.sixteen_ne_zero (a₄ a₆ : F)
    [(shortWeierstrassCurve a₄ a₆).IsElliptic] :
    (16 : F) ≠ 0 := by
  intro h16
  exact (shortWeierstrassCurve a₄ a₆).isUnit_Δ.ne_zero (by
    rw [shortWeierstrassCurve.Δ_eq]
    rw [show (-16 : F) = -(16 : F) from by norm_num, h16, neg_zero, zero_mul])

/-- For an elliptic short Weierstrass curve, the quantity
$4 a_4^3 + 27 a_6^2 \neq 0$ (it is essentially the discriminant up to a unit). -/
lemma shortWeierstrassCurve.denominator_ne_zero (a₄ a₆ : F)
    [(shortWeierstrassCurve a₄ a₆).IsElliptic] :
    4 * a₄ ^ 3 + 27 * a₆ ^ 2 ≠ 0 := by
  intro heq
  exact (shortWeierstrassCurve a₄ a₆).isUnit_Δ.ne_zero (by
    rw [shortWeierstrassCurve.Δ_eq, heq, mul_zero])

/-- Closed form for the $j$-invariant of a short Weierstrass curve:
$j = 1728 \cdot \dfrac{4 a_4^3}{4 a_4^3 + 27 a_6^2}$. -/
theorem j_invariant_short_weierstrass_eq (a₄ a₆ : F)
    [(shortWeierstrassCurve a₄ a₆).IsElliptic] :
    (shortWeierstrassCurve a₄ a₆).j =
      1728 * (4 * a₄ ^ 3) / (4 * a₄ ^ 3 + 27 * a₆ ^ 2) := by
  rw [eq_div_iff (shortWeierstrassCurve.denominator_ne_zero a₄ a₆)]
  have h_jΔ := WeierstrassCurve.j_mul_Δ_eq_c₄_cube (shortWeierstrassCurve a₄ a₆)
  rw [shortWeierstrassCurve.Δ_eq, shortWeierstrassCurve.c₄_eq] at h_jΔ
  apply mul_left_cancel₀
    (neg_ne_zero.mpr (shortWeierstrassCurve.sixteen_ne_zero a₄ a₆) : (-16 : F) ≠ 0)
  linear_combination h_jΔ

end JInvariantFormula

/-- The chosen curve `ellipticCurveOfJ j` indeed has $j$-invariant $j$. -/
lemma ellipticCurveOfJ_jInvariant {k : Type*} [Field k] (j : k) :
    (ellipticCurveOfJ j).jInvariant = j :=
  (j_invariant_surjective j).choose_spec

/-- Surjectivity of the $j$-invariant function $E \mapsto j(E)$ on elliptic
curves over $k$, restated as `Function.Surjective`. -/
theorem j_invariant_surjective_fun {k : Type*} [Field k] :
    Function.Surjective (EllipticCurveOver.jInvariant (k := k)) :=
  j_invariant_surjective

section Jacobian

variable {k : Type*} [Field k]

/-- Definitional unfolding: $E(k)$ is the affine points of the underlying
Weierstrass curve. -/
theorem EllipticCurveOver.RationalPoints_def (E : EllipticCurveOver k) :
    E.RationalPoints = E.curve.toAffine.Point := by
  unfold EllipticCurveOver.RationalPoints
  rfl

end Jacobian

variable {k : Type u} [Field k] [NumberField k]

/-- The range of the embedding $Ш(E/k) \hookrightarrow \mathrm{WC}(E/k)$ equals
the kernel of the localization map, providing the kernel description of the
Tate–Shafarevich group. -/
theorem TateShafarevich.range_eq_ker_axiom {k : Type u} [Field k] [NumberField k]
    (E : EllipticCurveOver k) :
    (TateShafarevich.toWC E).range = TateShafarevich.asKernel E := by
  rw [TateShafarevich.toWC, AddSubgroup.subtype_range]
  ext x
  constructor
  · intro hx
    rw [TateShafarevich.asKernel, AddMonoidHom.mem_ker]
    simp only [WeilChateletGroup.localizationMap, WeilChateletGroup.localizationMapAxiom]
    funext v
    simp only [AddMonoidHom.mk'_apply]
    exact (TateShafarevich.mem_iff E x).mp hx v
  · intro hx
    rw [TateShafarevich.asKernel, AddMonoidHom.mem_ker] at hx
    rw [TateShafarevich.mem_iff]
    intro v
    have hv : (WeilChateletGroup.localizationMapAxiom E x) v = (0 : LocalWCProduct E) v := by
      rw [show WeilChateletGroup.localizationMapAxiom E x = (0 : LocalWCProduct E) from by
        change (WeilChateletGroup.localizationMap E) x = 0; exact hx]
    simp only [WeilChateletGroup.localizationMapAxiom, AddMonoidHom.mk'_apply] at hv
    exact hv

/-- User-facing form of `TateShafarevich.range_eq_ker_axiom`: the image of
$Ш(E/k)$ in $\mathrm{WC}(E/k)$ is exactly the kernel of the localization map. -/
theorem TateShafarevich.range_eq_ker (E : EllipticCurveOver k) :
    (TateShafarevich.toWC E).range = TateShafarevich.asKernel E :=
  TateShafarevich.range_eq_ker_axiom E

/-- Membership criterion: $x \in Ш(E/k)$ iff its image under the localization
map is zero. -/
theorem mem_tateShafarevich_asKernel_iff (E : EllipticCurveOver k)
    (x : WeilChateletGroup E) :
    x ∈ TateShafarevich.asKernel E ↔ WeilChateletGroup.localizationMap E x = 0 :=
  Iff.rfl

theorem GenusOneCurve.PointOverAlgClosure.nonempty {k : Type u} [Field k]
    (C : GenusOneCurve k) : Nonempty (C.PointOverAlgClosure) :=
  ⟨(0 : (C.Jacobian.curve.baseChange (AlgebraicClosure k)).toAffine.Point)⟩

/-- Changing the base point $O \mapsto O'$ on a genus-one curve $C$ yields an
isomorphism of the associated elliptic curves over $\bar k$ via an explicit
Weierstrass variable change. -/
theorem GenusOneCurve.translationIsomorphism {k : Type u} [Field k]
    (C : GenusOneCurve k) (O O' : C.PointOverAlgClosure) :
    ∃ σ : WeierstrassCurve.VariableChange (AlgebraicClosure k),
      (C.ellipticCurveAtBasePoint O').curve = σ • (C.ellipticCurveAtBasePoint O).curve :=
  ⟨C.weierstrassModel O' * (C.weierstrassModel O)⁻¹,
    by simp only [ellipticCurveAtBasePoint, mul_smul, inv_smul_smul]⟩

private theorem isElliptic_baseChange_closure {K : Type*} [Field K]
    (W : WeierstrassCurve K) [W.IsElliptic] :
    (W.baseChange (AlgebraicClosure K)).IsElliptic :=
  inferInstanceAs (W.map (algebraMap K (AlgebraicClosure K))).IsElliptic

attribute [local instance] isElliptic_baseChange_closure

/-- The $j$-invariant of the elliptic curve $C_O$ associated to $C$ at a base
point $O$ is independent of the choice of base point. -/
theorem GenusOneCurve.jInvariant_eq_of_basePoints
    {k : Type u} [Field k] (C : GenusOneCurve k)
    (O O' : C.PointOverAlgClosure) :
    (C.ellipticCurveAtBasePoint O).jInvariant =
      (C.ellipticCurveAtBasePoint O').jInvariant := by

  have : C.Jacobian.curve.IsElliptic := C.Jacobian.isElliptic
  simp only [EllipticCurveOver.jInvariant, ellipticCurveAtBasePoint, variableChange_j]

/-- Definitional unfolding: $j(C) = j(\mathrm{Jac}(C))$. -/
@[simp]
theorem GenusOneCurve.jInvariant_eq_jacobian_jInvariant
    {k : Type u} [Field k] (C : GenusOneCurve k) :
    C.jInvariant = C.Jacobian.jInvariant := by
  unfold shortWeierstrassCurve.GenusOneCurve.jInvariant
  rfl

/-- **Theorem 26.4 ($\Rightarrow$).** If $W_1$ and $W_2$ become isomorphic over
the algebraic closure $\bar k$, then they have the same $j$-invariant. -/
theorem j_eq_of_isomorphic_over_closure
    {k : Type*} [Field k]
    (W₁ W₂ : WeierstrassCurve k) [W₁.IsElliptic] [W₂.IsElliptic]
    (h : ∃ (C : WeierstrassCurve.VariableChange (AlgebraicClosure k)),
      C • (W₁.baseChange (AlgebraicClosure k)) =
      W₂.baseChange (AlgebraicClosure k)) :
    W₁.j = W₂.j := by
  obtain ⟨C, hC⟩ := h
  have h1 := W₁.map_j (algebraMap k (AlgebraicClosure k))
  have h2 := W₂.map_j (algebraMap k (AlgebraicClosure k))
  have h3 := variableChange_j (W₁.baseChange (AlgebraicClosure k)) C
  have h4 : (C • W₁.baseChange (AlgebraicClosure k)).j =
    (W₂.baseChange (AlgebraicClosure k)).j := by simp only [hC]
  have h5 : (W₁.baseChange (AlgebraicClosure k)).j =
    (W₂.baseChange (AlgebraicClosure k)).j := h3.symm.trans h4
  change (W₁.map (algebraMap k (AlgebraicClosure k))).j =
    (W₂.map (algebraMap k (AlgebraicClosure k))).j at h5
  rw [h1, h2] at h5
  exact (algebraMap k (AlgebraicClosure k)).injective h5

/-- **Theorem 26.4 ($\Leftarrow$).** If two elliptic Weierstrass curves over
$k$ share the same $j$-invariant, they become isomorphic after base change to
$\bar k$. -/
theorem isomorphic_over_closure_of_j_eq
    {k : Type*} [Field k]
    (W₁ W₂ : WeierstrassCurve k) [W₁.IsElliptic] [W₂.IsElliptic]
    (hj : W₁.j = W₂.j) :
    ∃ (C : WeierstrassCurve.VariableChange (AlgebraicClosure k)),
      C • (W₁.baseChange (AlgebraicClosure k)) =
      W₂.baseChange (AlgebraicClosure k) := by
  have h1 := W₁.map_j (algebraMap k (AlgebraicClosure k))
  have h2 := W₂.map_j (algebraMap k (AlgebraicClosure k))
  have hj' : (W₁.baseChange (AlgebraicClosure k)).j =
      (W₂.baseChange (AlgebraicClosure k)).j := by
    change (W₁.map (algebraMap k (AlgebraicClosure k))).j =
      (W₂.map (algebraMap k (AlgebraicClosure k))).j
    rw [h1, h2, hj]
  exact exists_variableChange_of_j_eq _ _ hj'

/-- **Theorem 26.4.** Two elliptic Weierstrass curves over $k$ have equal
$j$-invariant if and only if they become isomorphic over the algebraic closure
$\bar k$. -/
theorem j_invariant_iff_isomorphic_over_closure
    {k : Type*} [Field k]
    (W₁ W₂ : WeierstrassCurve k) [W₁.IsElliptic] [W₂.IsElliptic] :
    W₁.j = W₂.j ↔
    ∃ (C : WeierstrassCurve.VariableChange (AlgebraicClosure k)),
      C • (W₁.baseChange (AlgebraicClosure k)) =
      W₂.baseChange (AlgebraicClosure k) :=
  ⟨isomorphic_over_closure_of_j_eq W₁ W₂, j_eq_of_isomorphic_over_closure W₁ W₂⟩

end
