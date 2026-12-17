module
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.AlgebraicGeometryI.code.LinearEquivDivisors.Part3
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option linter.overlappingInstances false
open LinearEquivDivisors
open scoped nonZeroDivisors


/--
[WeilDivisor.degree_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/LinearEquivDivisors.lean)
-/
@[path]
private lemma main :
-- imply
  WeilDivisor.degree (0 : WeilDivisorGroup Y) = 0 := by
-- proof
  simp [WeilDivisor.degree, Finsupp.sum_zero_index]

/--
[WeilDivisor.degree_add](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/LinearEquivDivisors.lean)
-/
@[path]
private lemma degree_add_path
  [DecidableEq Y]
  {D₁ D₂ : WeilDivisorGroup Y} :
-- imply
  WeilDivisor.degree (D₁ + D₂) = WeilDivisor.degree D₁ + WeilDivisor.degree D₂ := by
-- proof
  simp only [WeilDivisor.degree]
  rw [Finsupp.sum_add_index (by simp) (by intros; ring)]

/--
[WeilDivisor.degree_neg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/LinearEquivDivisors.lean)
-/
@[path]
private lemma degree_neg_path
  {D : WeilDivisorGroup Y} :
-- imply
  WeilDivisor.degree (-D) = -WeilDivisor.degree D := by
-- proof
  simp only [WeilDivisor.degree]
  rw [Finsupp.sum_neg_index (by simp)]
  simp [Finsupp.sum, Finset.sum_neg_distrib]

/--
[WeilDivisor.degree_sub](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/LinearEquivDivisors.lean)
-/
@[path]
private lemma degree_sub_path
  [DecidableEq Y]
  {D₁ D₂ : WeilDivisorGroup Y} :
-- imply
  WeilDivisor.degree (D₁ - D₂) = WeilDivisor.degree D₁ - WeilDivisor.degree D₂ := by
-- proof
  rw [sub_eq_add_neg, degree_add_path, degree_neg_path, sub_eq_add_neg]

/--
[WeilDivisor.degree_eq_of_linearlyEquiv](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/LinearEquivDivisors.lean)
-/
@[path]
private lemma degree_eq_of_linearlyEquiv_path
  [DecidableEq Y]
  {P : PrincipalDivisors Y}
  {D₁ D₂ : WeilDivisorGroup Y}
-- given
  (h₀ : ∀ D ∈ P, WeilDivisor.degree D = 0)
  (h : WeilLinearlyEquivalent P D₁ D₂) :
-- imply
  WeilDivisor.degree D₁ = WeilDivisor.degree D₂ := by
-- proof
  have := h₀ _ h
  rw [degree_sub_path] at this
  omega

/--
[mem_completeLinearSystem_isEffective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/LinearEquivDivisors.lean)
-/
@[path]
private lemma mem_completeLinearSystem_isEffective_path
  [DecidableEq Y]
  {P : PrincipalDivisors Y}
  {D D' : WeilDivisorGroup Y}
-- given
  (h : D' ∈ completeLinearSystem P D) :
-- imply
  WeilDivisor.IsEffective D' :=
-- proof
  h.1

/--
[mem_completeLinearSystem_equiv](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/LinearEquivDivisors.lean)
-/
@[path]
private lemma mem_completeLinearSystem_equiv_path
  [DecidableEq Y]
  {P : PrincipalDivisors Y}
  {D D' : WeilDivisorGroup Y}
-- given
  (h : D' ∈ completeLinearSystem P D) :
-- imply
  WeilLinearlyEquivalent P D' D :=
-- proof
  h.2

/--
[self_mem_completeLinearSystem](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/LinearEquivDivisors.lean)
-/
@[path]
private lemma self_mem_completeLinearSystem_path
  [DecidableEq Y]
  {P : PrincipalDivisors Y}
  {D : WeilDivisorGroup Y}
-- given
  (h₀ : WeilDivisor.IsEffective D) :
-- imply
  D ∈ completeLinearSystem P D :=
-- proof
  ⟨h₀, WeilLinearlyEquivalent.refl P D⟩

/--
[completeLinearSystem_top_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/LinearEquivDivisors.lean)
-/
@[path]
private lemma completeLinearSystem_top_eq_path
  [DecidableEq Y]
  {D : WeilDivisorGroup Y} :
-- imply
  completeLinearSystem ⊤ D = {D' | WeilDivisor.IsEffective D'} := by
-- proof
  ext D'
  simp [completeLinearSystem, WeilLinearlyEquivalent]

/--
[completeLinearSystem_bot_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/LinearEquivDivisors.lean)
-/
@[path]
private lemma completeLinearSystem_bot_eq_path
  [DecidableEq Y]
  {D : WeilDivisorGroup Y} :
-- imply
  completeLinearSystem ⊥ D = {D' | WeilDivisor.IsEffective D' ∧ D' = D} := by
-- proof
  ext D'
  simp [completeLinearSystem, WeilLinearlyEquivalent, AddSubgroup.mem_bot, sub_eq_zero]

/--
[cartierLinearlyEquivalent_equivalence](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/LinearEquivDivisors.lean)
-/
@[path]
private lemma cartierLinearlyEquivalent_equivalence_path
  [DecidableEq (Y : Type u)] [CommRing A] [IsDomain A] [IsDedekindDomain A] :
-- imply
  Equivalence (fun I J : (Ideal A)⁰ => CartierDivisor.LinearlyEquivalent A I J) :=
-- proof
  ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

/--
[cartierDivisor_principal_iff_trivialClass](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/LinearEquivDivisors.lean)
-/
@[path]
private lemma cartierDivisor_principal_iff_trivialClass_path
  [DecidableEq (Y : Type u)]
  [CommRing A]
  [IsDomain A]
  [IsDedekindDomain A]
  {I : Ideal A}
-- given
  (h₀ : I ∈ (Ideal A)⁰) :
-- imply
  ClassGroup.mk0 ⟨I, h₀⟩ = 1 ↔ Submodule.IsPrincipal I :=
-- proof
  ClassGroup.mk0_eq_one_iff h₀

/--
[completeLinearSystemDim_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/LinearEquivDivisors.lean)
-/
@[path]
private lemma completeLinearSystemDim_eq_path
  [DecidableEq (Y : Type u)] [Field k] [AddCommGroup V] [Module k V] [Module.Finite k V] :
-- imply
  completeLinearSystemDim k V = (Module.finrank k V : ℤ) - 1 :=
-- proof
  rfl

/--
[completeLinearSystemDim_nonneg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/LinearEquivDivisors.lean)
-/
@[path]
private lemma completeLinearSystemDim_nonneg_path
  [DecidableEq (Y : Type u)]
  [Field k]
  [AddCommGroup V]
  [Module k V]
  [Module.Finite k V]
-- given
  (h₀ : 0 < Module.finrank k V) :
-- imply
  0 ≤ completeLinearSystemDim k V := by
-- proof
  simp [completeLinearSystemDim]
  have hfin : 1 ≤ Module.finrank k V := h₀
  omega

/--
[completeLinearSystem_nonempty_of_nontrivial](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/LinearEquivDivisors.lean)
-/
@[path]
private lemma completeLinearSystem_nonempty_of_nontrivial_path
  [DecidableEq (Y : Type u)] [Field k] [AddCommGroup V] [Module k V] [Nontrivial V] :
-- imply
  Nonempty (Projectivization k V) :=
-- proof
  inferInstance

/--
[WeilDivisor.IsEffective_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/LinearEquivDivisors.lean)
-/
@[path]
private lemma isEffective_zero_path
  [DecidableEq Y] :
-- imply
  WeilDivisor.IsEffective (0 : WeilDivisorGroup Y) :=
-- proof
  fun _ => le_refl 0

/--
[WeilDivisor.IsEffective_add](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/LinearEquivDivisors.lean)
-/
@[path]
private lemma isEffective_add_path
  [DecidableEq Y]
  {D₁ D₂ : WeilDivisorGroup Y}
-- given
  (h₀ : WeilDivisor.IsEffective D₁)
  (h₁ : WeilDivisor.IsEffective D₂) :
-- imply
  WeilDivisor.IsEffective (D₁ + D₂) :=
-- proof
  fun y => by simp [Finsupp.add_apply]; exact add_nonneg (h₀ y) (h₁ y)


public abbrev LinearEquivDivisors.WeilDivisor.degree_zero := @main
public abbrev LinearEquivDivisors.WeilDivisor.degree_add := @degree_add_path
public abbrev LinearEquivDivisors.WeilDivisor.degree_neg := @degree_neg_path
public abbrev LinearEquivDivisors.WeilDivisor.degree_sub := @degree_sub_path
public abbrev LinearEquivDivisors.WeilDivisor.degree_eq_of_linearlyEquiv
  [DecidableEq Y]
  {P : PrincipalDivisors Y}
  {D₁ D₂ : WeilDivisorGroup Y}
-- given
  (hP : ∀ D ∈ P, WeilDivisor.degree D = 0)
  (h : WeilLinearlyEquivalent P D₁ D₂) :
-- imply
  WeilDivisor.degree D₁ = WeilDivisor.degree D₂ :=
-- proof
  degree_eq_of_linearlyEquiv_path (h₀ := hP) h
public abbrev LinearEquivDivisors.mem_completeLinearSystem_isEffective := @mem_completeLinearSystem_isEffective_path
public abbrev LinearEquivDivisors.mem_completeLinearSystem_equiv := @mem_completeLinearSystem_equiv_path
public abbrev LinearEquivDivisors.self_mem_completeLinearSystem
  [DecidableEq Y]
  {P : PrincipalDivisors Y}
  {D : WeilDivisorGroup Y}
-- given
  (hD : WeilDivisor.IsEffective D) :
-- imply
  D ∈ completeLinearSystem P D :=
-- proof
  self_mem_completeLinearSystem_path (h₀ := hD)
public abbrev LinearEquivDivisors.completeLinearSystem_top_eq := @completeLinearSystem_top_eq_path
public abbrev LinearEquivDivisors.completeLinearSystem_bot_eq := @completeLinearSystem_bot_eq_path
public abbrev LinearEquivDivisors.cartierLinearlyEquivalent_equivalence := @cartierLinearlyEquivalent_equivalence_path
public abbrev LinearEquivDivisors.cartierDivisor_principal_iff_trivialClass
  [DecidableEq (Y : Type u)]
  {A : Type*}
  [CommRing A]
  [IsDomain A]
  [IsDedekindDomain A]
  {I : Ideal A}
-- given
  (hI : I ∈ (Ideal A)⁰) :
-- imply
  ClassGroup.mk0 ⟨I, hI⟩ = 1 ↔ Submodule.IsPrincipal I :=
-- proof
  cartierDivisor_principal_iff_trivialClass_path (Y := Y) (h₀ := hI)
public abbrev LinearEquivDivisors.completeLinearSystemDim_eq := @completeLinearSystemDim_eq_path
public abbrev LinearEquivDivisors.completeLinearSystemDim_nonneg
  [DecidableEq (Y : Type u)]
  {k : Type*}
  [Field k]
  {V : Type*}
  [AddCommGroup V]
  [Module k V]
  [Module.Finite k V]
-- given
  (hV : 0 < Module.finrank k V) :
-- imply
  0 ≤ completeLinearSystemDim k V :=
-- proof
  completeLinearSystemDim_nonneg_path (Y := Y) (h₀ := hV)
public abbrev LinearEquivDivisors.completeLinearSystem_nonempty_of_nontrivial := @completeLinearSystem_nonempty_of_nontrivial_path
public abbrev LinearEquivDivisors.WeilDivisor.IsEffective_zero := @isEffective_zero_path
public abbrev LinearEquivDivisors.WeilDivisor.IsEffective_add
  [DecidableEq Y]
  {D₁ D₂ : WeilDivisorGroup Y}
-- given
  (h₁ : WeilDivisor.IsEffective D₁)
  (h₂ : WeilDivisor.IsEffective D₂) :
-- imply
  WeilDivisor.IsEffective (D₁ + D₂) :=
-- proof
  isEffective_add_path (h₀ := h₁) (h₁ := h₂)

/--
[weilLinearlyEquivalent_equivalence](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/LinearEquivDivisors.lean)
-/
@[path]
private lemma weilLinearlyEquivalent_equivalence_eq_path
  {P : PrincipalDivisors Y} :
-- imply
  Equivalence (WeilLinearlyEquivalent P) :=
-- proof
  LinearEquivDivisors.weilLinearlyEquivalent_equivalence P

/--
[WeilLinearlyEquivalent.refl](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/LinearEquivDivisors.lean)
-/
@[path]
private lemma refl_eq_path
  {P : PrincipalDivisors Y}
  {D : WeilDivisorGroup Y} :
-- imply
  WeilLinearlyEquivalent P D D :=
-- proof
  LinearEquivDivisors.WeilLinearlyEquivalent.refl P D

/--
[WeilLinearlyEquivalent.symm](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/LinearEquivDivisors.lean)
-/
@[path]
private lemma symm_eq_path
  {P : PrincipalDivisors Y}
  {D₁ D₂ : WeilDivisorGroup Y}
-- given
  (h : WeilLinearlyEquivalent P D₁ D₂) :
-- imply
  WeilLinearlyEquivalent P D₂ D₁ :=
-- proof
  LinearEquivDivisors.WeilLinearlyEquivalent.symm P h

/--
[WeilLinearlyEquivalent.trans](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/LinearEquivDivisors.lean)
-/
@[path]
private lemma trans_eq_path
  {P : PrincipalDivisors Y}
  {D₁ D₂ D₃ : WeilDivisorGroup Y}
-- given
  (h₀ : WeilLinearlyEquivalent P D₁ D₂)
  (h₁ : WeilLinearlyEquivalent P D₂ D₃) :
-- imply
  WeilLinearlyEquivalent P D₁ D₃ :=
-- proof
  LinearEquivDivisors.WeilLinearlyEquivalent.trans P h₀ h₁


public abbrev weilLinearlyEquivalent_equivalence_eq := @weilLinearlyEquivalent_equivalence_eq_path
public abbrev refl_eq := @refl_eq_path
public abbrev symm_eq := @symm_eq_path
public abbrev trans_eq
  {P : PrincipalDivisors Y}
  {D₁ D₂ D₃ : WeilDivisorGroup Y}
-- given
  (h₁ : WeilLinearlyEquivalent P D₁ D₂)
  (h₂ : WeilLinearlyEquivalent P D₂ D₃) :
-- imply
  WeilLinearlyEquivalent P D₁ D₃ :=
-- proof
  trans_eq_path (h₀ := h₁) (h₁ := h₂)


-- created on 2026-10-23
-- updated on 2026-12-17
