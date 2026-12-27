module
public import Structure.v1.Atlas.ArithmeticGeometry.code.WeilChatelet
public import Def.v1.Atlas.ArithmeticGeometry.code.Torsors
public import Def.v1.Atlas.ArithmeticGeometry.code.EllipticCurves.Part7
public import Theorem.Scheme.Atlas.v1.ArithmeticGeometry.code.EllipticCurves
public import Theorem.Scheme.Atlas.v1.ArithmeticGeometry.code.Divisors
public import Def.v1.Atlas.ArithmeticGeometry.code.Divisors.Part11
public import Theorem.v1.Atlas.ArithmeticGeometry.code.WeilChatelet.Part2


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/WeilChatelet.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
universe u

/-- Build an `AddTorsor G P` from any bijection $e \colon P \simeq G$, by transporting the
addition: $g +_v p := e^{-1}(g + e(p))$. -/
@[expose, reducible]
def addTorsorOfEquiv (G : Type*) [AddGroup G] (P : Type*) [Nonempty P]
    (e : P ≃ G) : AddTorsor G P where
  vadd g p := e.symm (g + e p)
  zero_vadd p := by
    show e.symm (0 + e p) = p
    rw [zero_add, Equiv.symm_apply_apply]
  add_vadd g₁ g₂ p := by
    show e.symm ((g₁ + g₂) + e p) = e.symm (g₁ + e (e.symm (g₂ + e p)))
    rw [Equiv.apply_symm_apply, add_assoc]
  vsub p₁ p₂ := e p₁ - e p₂
  vsub_vadd' p₁ p₂ := by
    show e.symm (e p₁ - e p₂ + e p₂) = p₁
    rw [sub_add_cancel, Equiv.symm_apply_apply]
  vadd_vsub' g p := by
    show e (e.symm (g + e p)) - e p = g
    rw [Equiv.apply_symm_apply, add_sub_cancel_right]

namespace ETorsor

variable {k : Type u} [Field k] {W : WeierstrassCurve k} [W.IsElliptic]
  {E_pts : Type u} [AddCommGroup E_pts]

/-- Two $E$-torsors $T_1, T_2$ are *equivalent* if there is a $k$-isomorphism $C_{T_1} \simeq C_{T_2}$
that intertwines the $E$-actions: $e(p +_v q) = p +_v e(q)$. -/
@[expose]
def Equiv (T₁ T₂ : ETorsor k W E_pts) : Prop :=
  ∃ (e : T₁.C_pts ≃ T₂.C_pts),
    IsKIsomorphism k T₁.C_pts T₂.C_pts e ∧
    (haveI := T₁.torsor.toAddTorsor
     haveI := T₂.torsor.toAddTorsor
     ∀ (p : E_pts) (q : T₁.C_pts), e (p +ᵥ q) = p +ᵥ (e q))
end ETorsor

noncomputable section


variable {k : Type u} [Field k] {W : WeierstrassCurve k} [W.IsElliptic]
  {E_pts : Type u} [AddCommGroup E_pts] {C_pts : Type u}


namespace ETorsorPic

section PiConstruction

variable {E_pts : Type u} [AddCommGroup E_pts]
  {C_pts : Type u} [AddTorsor E_pts C_pts]

section Pic0IsoE

variable {E_pts : Type u} [AddCommGroup E_pts]
  {C_pts : Type u} [AddTorsor E_pts C_pts]
  {DivZero : Type u} [AddCommGroup DivZero]
  (PrincDiv : AddSubgroup DivZero)
  (π : DivZero →+ E_pts)

/-- The Abel-Jacobi isomorphism: assuming the abstract divisor data and surjectivity of $\pi$,
one has $\mathrm{Pic}^0(C) = \mathrm{Div}^0/\mathrm{Princ} \cong E$. -/
noncomputable def pic0_addEquiv_E
    {DivZero_E : Type u} [AddCommGroup DivZero_E]
    (data : EllipticCurveDivisorData E_pts DivZero DivZero_E PrincDiv π)
    (habel_converse : data.PrincDiv_E ≤ data.σ_E.ker)
    (hfunc_field_converse : ∀ D, D ∈ PrincDiv → data.τ D ∈ data.PrincDiv_E)
    (hπ_surj : Function.Surjective π) : DivZero ⧸ PrincDiv ≃+ E_pts :=
  have hπ_ker_le : π.ker ≤ PrincDiv := abel_jacobi_ker_le_princDiv PrincDiv π data
  have hπ_principal_in_ker : PrincDiv ≤ π.ker :=
    princDiv_le_ker_pi PrincDiv π data habel_converse hfunc_field_converse
  (piMap_ker_eq_princDiv PrincDiv π hπ_ker_le hπ_principal_in_ker) ▸
    QuotientAddGroup.quotientKerEquivOfSurjective π hπ_surj

end Pic0IsoE

section ConcretePic0Iso

variable (PrincDiv : AddSubgroup (C_pts →₀ ℤ)) (Q₀ : C_pts)

/-- Theorem 26.17 (concrete form): the Abel-Jacobi isomorphism
$\mathrm{Pic}^0(C) \cong E$ obtained from the concrete `piMap` and a divisor data. -/
noncomputable def theorem_26_17_pic0_iso
    {DivZero_E : Type u} [AddCommGroup DivZero_E]
    (data : EllipticCurveDivisorData E_pts (C_pts →₀ ℤ) DivZero_E PrincDiv (piMap Q₀))
    (habel_converse : data.PrincDiv_E ≤ data.σ_E.ker)
    (hfunc_field_converse : ∀ D, D ∈ PrincDiv → data.τ D ∈ data.PrincDiv_E) :
    (C_pts →₀ ℤ) ⧸ PrincDiv ≃+ E_pts :=
  pic0_addEquiv_E PrincDiv (piMap Q₀) data habel_converse hfunc_field_converse
    (piMap_surjective Q₀)

end ConcretePic0Iso
end PiConstruction
end ETorsorPic
end
