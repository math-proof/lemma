module
import all Def.v1.Atlas.ArithmeticGeometry.code.WeilChatelet
import all Def.v1.Atlas.ArithmeticGeometry.code.WeilChatelet.Part2

public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.ArithmeticGeometry.code.WeilChatelet.Part2

public section

universe u
namespace ETorsorPic

section PiConstruction

variable {E_pts : Type u} [AddCommGroup E_pts]
  {C_pts : Type u} [AddTorsor E_pts C_pts]

/-- Comparison of two base points: $\mathrm{piMap}\,Q_0(D) - \mathrm{piMap}\,Q_1(D) =
\deg(D) \cdot (Q_1 -_v Q_0)$. -/
theorem piMap_sub_eq_deg_smul (Q₀ Q₁ : C_pts) (D : C_pts →₀ ℤ) :
    piMap Q₀ D - piMap Q₁ D = piDegreeMap D • (Q₁ -ᵥ Q₀ : E_pts) := by
  induction D using Finsupp.induction_linear with
  | zero => simp [piMap, piDegreeMap]
  | add D₁ D₂ ih₁ ih₂ =>
    simp only [map_add]
    have : piMap Q₀ D₁ + piMap Q₀ D₂ - (piMap Q₁ D₁ + piMap Q₁ D₂) =
        (piMap Q₀ D₁ - piMap Q₁ D₁) + (piMap Q₀ D₂ - piMap Q₁ D₂) := by abel
    rw [this, ih₁, ih₂, ← add_smul]
  | single P n =>
    simp only [piMap_single, piDegreeMap_single]
    rw [← smul_sub, vsub_sub_vsub_cancel_left]

/-- On divisors of degree zero, the Abel-Jacobi map is independent of the chosen base point. -/
theorem piMap_independent (Q₀ Q₁ : C_pts) (D : C_pts →₀ ℤ)
    (hD : piDegreeMap D = 0) : piMap Q₀ D = piMap Q₁ D := by
  have h := piMap_sub_eq_deg_smul Q₀ Q₁ D
  rw [hD, zero_smul] at h
  exact sub_eq_zero.mp h


end PiConstruction

section Pic0IsoE

variable {E_pts : Type u} [AddCommGroup E_pts]
  {C_pts : Type u} [AddTorsor E_pts C_pts]
  {DivZero : Type u} [AddCommGroup DivZero]
  (PrincDiv : AddSubgroup DivZero)
  (π : DivZero →+ E_pts)

/-- Compatibility: the Abel-Jacobi isomorphism sends the class $[D]$ of a divisor $D$ to its image
$\pi(D)$ in $E$. -/
theorem pic0_addEquiv_E_mk
    {DivZero_E : Type u} [AddCommGroup DivZero_E]
    (data : EllipticCurveDivisorData E_pts DivZero DivZero_E PrincDiv π)
    (habel_converse : data.PrincDiv_E ≤ data.σ_E.ker)
    (hfunc_field_converse : ∀ D, D ∈ PrincDiv → data.τ D ∈ data.PrincDiv_E)
    (hπ_surj : Function.Surjective π) (D : DivZero) :
    pic0_addEquiv_E PrincDiv π data habel_converse hfunc_field_converse hπ_surj
      (QuotientAddGroup.mk' PrincDiv D) = π D := by
  unfold pic0_addEquiv_E
  generalize piMap_ker_eq_princDiv PrincDiv π
    (abel_jacobi_ker_le_princDiv PrincDiv π data)
    (princDiv_le_ker_pi PrincDiv π data habel_converse hfunc_field_converse) = hk
  subst hk
  simp [QuotientAddGroup.quotientKerEquivOfSurjective,
        QuotientAddGroup.quotientKerEquivOfRightInverse]
  rfl

/-- The Abel-Jacobi isomorphism is additive: $\Phi(x + y) = \Phi(x) + \Phi(y)$. -/
theorem pic0_addEquiv_E_map_add
    {DivZero_E : Type u} [AddCommGroup DivZero_E]
    (data : EllipticCurveDivisorData E_pts DivZero DivZero_E PrincDiv π)
    (habel_converse : data.PrincDiv_E ≤ data.σ_E.ker)
    (hfunc_field_converse : ∀ D, D ∈ PrincDiv → data.τ D ∈ data.PrincDiv_E)
    (hπ_surj : Function.Surjective π) (x y : DivZero ⧸ PrincDiv) :
    pic0_addEquiv_E PrincDiv π data habel_converse hfunc_field_converse hπ_surj (x + y) =
    pic0_addEquiv_E PrincDiv π data habel_converse hfunc_field_converse hπ_surj x +
    pic0_addEquiv_E PrincDiv π data habel_converse hfunc_field_converse hπ_surj y :=
  map_add _ x y

/-- The Abel-Jacobi isomorphism sends $0$ to $0$. -/
theorem pic0_addEquiv_E_map_zero
    {DivZero_E : Type u} [AddCommGroup DivZero_E]
    (data : EllipticCurveDivisorData E_pts DivZero DivZero_E PrincDiv π)
    (habel_converse : data.PrincDiv_E ≤ data.σ_E.ker)
    (hfunc_field_converse : ∀ D, D ∈ PrincDiv → data.τ D ∈ data.PrincDiv_E)
    (hπ_surj : Function.Surjective π) :
    pic0_addEquiv_E PrincDiv π data habel_converse hfunc_field_converse hπ_surj 0 = 0 :=
  map_zero _

end Pic0IsoE

section ConcretePic0Iso

variable {E_pts : Type u} [AddCommGroup E_pts]
  {C_pts : Type u} [AddTorsor E_pts C_pts]
  (PrincDiv : AddSubgroup (C_pts →₀ ℤ))
  (Q₀ : C_pts)

/-- Surjectivity statement from Theorem 26.17: `piMap Q₀` is surjective. -/
theorem theorem_26_17_surjective :
    Function.Surjective (piMap Q₀ : (C_pts →₀ ℤ) →+ E_pts) :=
  piMap_surjective Q₀

/-- Kernel-containment statement from Theorem 26.17: $\ker(\mathrm{piMap}\,Q_0) \subseteq \mathrm{Princ}$. -/
theorem theorem_26_17_ker_le_princDiv
    {DivZero_E : Type u} [AddCommGroup DivZero_E]
    (data : EllipticCurveDivisorData E_pts (C_pts →₀ ℤ) DivZero_E PrincDiv (piMap Q₀)) :
    (piMap Q₀).ker ≤ PrincDiv :=
  abel_jacobi_ker_le_princDiv PrincDiv (piMap Q₀) data

/-- Reverse containment from Theorem 26.17: $\mathrm{Princ} \subseteq \ker(\mathrm{piMap}\,Q_0)$. -/
theorem theorem_26_17_princDiv_le_ker
    {DivZero_E : Type u} [AddCommGroup DivZero_E]
    (data : EllipticCurveDivisorData E_pts (C_pts →₀ ℤ) DivZero_E PrincDiv (piMap Q₀))
    (habel_converse : data.PrincDiv_E ≤ data.σ_E.ker)
    (hfunc_field_converse : ∀ D, D ∈ PrincDiv → data.τ D ∈ data.PrincDiv_E) :
    PrincDiv ≤ (piMap Q₀).ker :=
  princDiv_le_ker_pi PrincDiv (piMap Q₀) data habel_converse hfunc_field_converse

/-- Base-point independence from Theorem 26.17: for divisors of degree zero, `piMap` does not
depend on the chosen base point. -/
theorem theorem_26_17_independent (Q₁ : C_pts) (D : C_pts →₀ ℤ)
    (hD : piDegreeMap D = 0) : piMap Q₀ D = piMap Q₁ D :=
  piMap_independent Q₀ Q₁ D hD

end ConcretePic0Iso

end ETorsorPic
