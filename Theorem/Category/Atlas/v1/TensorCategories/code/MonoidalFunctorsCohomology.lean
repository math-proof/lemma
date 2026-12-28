module

public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.TensorCategories.code.MonoidalFunctorsCohomology.Part5
import all Def.v1.Atlas.TensorCategories.code.MonoidalFunctorsCohomology
import all Def.v1.Atlas.TensorCategories.code.MonoidalFunctorsCohomology.Part2
import all Def.v1.Atlas.TensorCategories.code.MonoidalFunctorsCohomology.Part3
import all Def.v1.Atlas.TensorCategories.code.MonoidalFunctorsCohomology.Part4
public section
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
open CategoryTheory

universe u v

section CommGroupLemmas

variable {A : Type*} [CommGroup A]

/-- Rearrangement lemma: `a * b * c⁻¹ * d⁻¹ = 1` is equivalent to `d * c = a * b` in a
commutative group. -/
lemma prod4_eq_one_iff {a b c d : A} :
    a * b * c⁻¹ * d⁻¹ = 1 ↔ d * c = a * b := by
  rw [eq_comm (a := d * c)]
  show a * b * c⁻¹ * d⁻¹ = 1 ↔ a * b = d * c
  rw [show (a * b * c⁻¹ * d⁻¹ : A) = a * b / (d * c) from by
    simp [div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_comm]]
  exact div_eq_one

/-- Rearrangement lemma in a commutative group: `x * (a * b * c⁻¹ * d⁻¹) * d * c = x * a * b`. -/
lemma comm_group_rearrange {x a b c d : A} :
    x * (a * b * c⁻¹ * d⁻¹) * d * c = x * a * b := by
  simp [mul_assoc, mul_comm, mul_left_comm, mul_inv_cancel]

end CommGroupLemmas

section CoboundarySquare

variable (G : Type u) [Group G] (A : Type v) [CommGroup A]

theorem d2_comp_d1 (η : Cochain1 G A) (g h l : G) :
    d2 G A (d1 G A η) g h l = 1 := by
  unfold d2 d1
  rw [show g * (h * l) = g * h * l from (mul_assoc g h l).symm]
  set a := η g; set b := η h; set c := η l
  set d := η (h * l); set e := η (g * h * l); set f := η (g * h)

  simp only [mul_inv_rev, inv_inv]

  calc b * c * d⁻¹ * (a * d * e⁻¹) * (e * (c⁻¹ * f⁻¹)) * (f * (b⁻¹ * a⁻¹))
      = (a * a⁻¹) * (b * b⁻¹) * (c * c⁻¹) * (d * d⁻¹) * (e * e⁻¹) * (f * f⁻¹) := by
        simp only [mul_comm, mul_left_comm, mul_assoc]
      _ = 1 := by simp [mul_inv_cancel]

end CoboundarySquare

section Cohomology

variable (G : Type u) [Group G] (A : Type v) [CommGroup A]
/-- Reformulation of the 2-cocycle condition: `μ(g, h) μ(gh, l) = μ(h, l) μ(g, hl)`. -/
theorem isCocycle2_iff_assoc (μ : Cochain2 G A) :
    IsCocycle2 G A μ ↔ ∀ g h l : G,
      μ g h * μ (g * h) l = μ h l * μ g (h * l) := by
  unfold IsCocycle2 d2
  constructor
  · intro hμ g h l
    have := hμ g h l
    rw [prod4_eq_one_iff] at this
    exact this
  · intro hμ g h l
    rw [prod4_eq_one_iff]
    exact hμ g h l

end Cohomology

section MonoidalStructureFromCocycle

variable {G : Type u} [Group G] {A : Type v} [CommGroup A]

end MonoidalStructureFromCocycle

section MonoidalFunctors

variable (G₁ : Type u) [Group G₁] (G₂ : Type u) [Group G₂]
variable (A : Type v) [CommGroup A]

/-- Equivalent reformulation: `μ` witnesses that the pullback of `ω₂` along `f` and the
3-cocycle `ω₁` are cohomologous via `d²μ`. -/
theorem isMonoidalFunctorData_iff_pullback (ω₁ : Cochain3' G₁ A) (ω₂ : Cochain3' G₂ A)
    (f : G₁ →* G₂) (μ : Cochain2 G₁ A) :
    IsMonoidalFunctorData G₁ G₂ A ω₁ ω₂ f μ ↔
    ∀ g h l : G₁, pullback3 G₁ G₂ A f ω₂ g h l = ω₁ g h l * d2 G₁ A μ g h l := by
  unfold IsMonoidalFunctorData pullback3 d2
  constructor
  ·

    intro hnat g h l
    have := hnat g h l

    calc ω₂ (f g) (f h) (f l)
        = ω₂ (f g) (f h) (f l) * μ g h * μ (g * h) l * (μ (g * h) l)⁻¹ * (μ g h)⁻¹ := by
          simp [mul_assoc, mul_inv_cancel]
      _ = ω₁ g h l * μ h l * μ g (h * l) * (μ (g * h) l)⁻¹ * (μ g h)⁻¹ := by rw [← this]
      _ = ω₁ g h l * (μ h l * μ g (h * l) * (μ (g * h) l)⁻¹ * (μ g h)⁻¹) := by
          simp [mul_assoc, mul_comm, mul_left_comm]
  ·

    intro hpb g h l
    have := hpb g h l

    calc ω₁ g h l * μ h l * μ g (h * l)
        = ω₁ g h l * (μ h l * μ g (h * l) * (μ (g * h) l)⁻¹ * (μ g h)⁻¹) * μ g h * μ (g * h) l :=
          comm_group_rearrange.symm
      _ = ω₂ (f g) (f h) (f l) * μ g h * μ (g * h) l := by rw [← this]

/-- A monoidal functor `(G₁, ω₁) → (G₂, ω₂)` with underlying group homomorphism `f` exists
if and only if `ω₁` and the pullback of `ω₂` are cohomologous. -/
theorem monoidalFunctor_exists_iff_cohomologous (ω₁ : Cochain3' G₁ A) (ω₂ : Cochain3' G₂ A)
    (f : G₁ →* G₂) :
    (∃ μ : Cochain2 G₁ A, IsMonoidalFunctorData G₁ G₂ A ω₁ ω₂ f μ) ↔
    Cohomologous3 G₁ A ω₁ (pullback3 G₁ G₂ A f ω₂) := by
  constructor
  ·

    rintro ⟨μ, hμ⟩
    exact ⟨μ, fun g h l =>
      ((isMonoidalFunctorData_iff_pullback G₁ G₂ A ω₁ ω₂ f μ).mp hμ) g h l⟩
  ·

    rintro ⟨μ, hμ⟩
    exact ⟨μ, (isMonoidalFunctorData_iff_pullback G₁ G₂ A ω₁ ω₂ f μ).mpr hμ⟩

end MonoidalFunctors

section MonoidalNatTrans

variable (G : Type u) [Group G] (A : Type v) [CommGroup A]

/-- The compatibility condition for `η` is equivalent to `μ'` being `μ` shifted by `d¹η`. -/
lemma isMonoidalNatTransData_iff_coboundary (μ μ' : Cochain2 G A) (η : Cochain1 G A) :
    IsMonoidalNatTransData G A μ μ' η ↔
    ∀ g h : G, μ' g h = μ g h * d1 G A η g h := by
  unfold IsMonoidalNatTransData d1
  constructor
  · intro H g h


    have key : μ' g h * η (g * h) = μ g h * η g * η h := by
      rw [← H g h]; simp [mul_comm, mul_left_comm]
    calc μ' g h = μ' g h * η (g * h) * (η (g * h))⁻¹ := by
            simp
          _ = μ g h * η g * η h * (η (g * h))⁻¹ := by rw [key]
          _ = μ g h * (η g * η h * (η (g * h))⁻¹) := by
            simp [mul_assoc]
  · intro H g h

    rw [H g h]
    simp [mul_assoc, mul_comm, mul_left_comm]

/-- A monoidal natural transformation between the monoidal structures on `Vec_G` defined
by `μ` and `μ'` exists if and only if `μ` and `μ'` are cohomologous as 2-cochains. -/
theorem monoidalNatTrans_iff_cohomologous2 (μ μ' : Cochain2 G A) :
    (∃ η : Cochain1 G A, IsMonoidalNatTransData G A μ μ' η) ↔
    Cohomologous2 G A μ μ' := by
  unfold Cohomologous2
  constructor
  · rintro ⟨η, hη⟩
    exact ⟨η, (isMonoidalNatTransData_iff_coboundary G A μ μ' η).mp hη⟩
  · rintro ⟨η, hη⟩
    exact ⟨η, (isMonoidalNatTransData_iff_coboundary G A μ μ' η).mpr hη⟩

end MonoidalNatTrans

section Classification

variable (G : Type u) [Group G] (A : Type v) [CommGroup A]

/-- Any monoidal natural transformation data `η` is automatically a monoidal natural
isomorphism, since values in a commutative group are always invertible. -/
lemma isMonoidalNatIso_of_isMonoidalNatTransData (μ μ' : Cochain2 G A)
    (η : Cochain1 G A) (h : IsMonoidalNatTransData G A μ μ' η) :
    IsMonoidalNatIso G A μ μ' η :=
  ⟨h, fun _ => (η _)⁻¹, fun _ => ⟨mul_inv_cancel _, inv_mul_cancel _⟩⟩

/-- A monoidal natural isomorphism between the monoidal structures defined by `μ` and `μ'`
exists if and only if `μ` and `μ'` are cohomologous. -/
theorem monoidal_iso_iff_cohomologous2 (μ μ' : Cochain2 G A) :
    (∃ η : Cochain1 G A, IsMonoidalNatIso G A μ μ' η) ↔
    Cohomologous2 G A μ μ' := by
  constructor
  ·
    rintro ⟨η, h_trans, _⟩
    exact (monoidalNatTrans_iff_cohomologous2 G A μ μ').mp ⟨η, h_trans⟩
  ·
    intro h_cohom
    obtain ⟨η, hη⟩ := (monoidalNatTrans_iff_cohomologous2 G A μ μ').mpr h_cohom
    exact ⟨η, isMonoidalNatIso_of_isMonoidalNatTransData G A μ μ' η hη⟩

/-- The classes of monoidal auto-equivalences with the same underlying monoidal structure
are classified by `H²(G, A)`. -/
theorem monoidal_autoequiv_classes_H2 (μ₁ μ₂ : Cochain2 G A) :
    (∃ η : Cochain1 G A, ∀ g h : G, μ₂ g h = μ₁ g h * d1 G A η g h) ↔
    @Quotient.mk _ (cohomologous2Setoid G A) μ₁ =
    @Quotient.mk _ (cohomologous2Setoid G A) μ₂ := by
  constructor
  · intro ⟨η, hη⟩
    apply Quotient.sound
    exact ⟨η, hη⟩
  · intro h
    exact Quotient.exact h

/-- Pullback along the identity homomorphism leaves a 3-cochain unchanged. -/
lemma pullback3_id (ω : Cochain3' G A) :
    pullback3 G G A (MonoidHom.id G) ω = ω := by
  funext g h l
  simp [pullback3]

/-- A monoidal equivalence (over the identity homomorphism) between `(G, ω₁)` and
`(G, ω₂)` exists if and only if `ω₁` and `ω₂` are cohomologous as 3-cochains. -/
theorem monoidal_equiv_iff_cohomologous3 (ω₁ ω₂ : Cochain3' G A) :
    (∃ μ : Cochain2 G A, IsMonoidalFunctorData G G A ω₁ ω₂ (MonoidHom.id G) μ) ↔
    Cohomologous3 G A ω₁ ω₂ := by
  rw [monoidalFunctor_exists_iff_cohomologous G G A ω₁ ω₂ (MonoidHom.id G),
      pullback3_id G A ω₂]

/-- Monoidal structures on the category of `G`-graded vector spaces with values in `A` are
parametrized by `H³(G, A)`. -/
theorem monoidal_structure_parametrized_by_H3 (ω₁ ω₂ : Cochain3' G A) :
    (∃ μ : Cochain2 G A, IsMonoidalFunctorData G G A ω₁ ω₂ (MonoidHom.id G) μ) ↔
    @Quotient.mk _ (cohomologous3Setoid G A) ω₁ =
    @Quotient.mk _ (cohomologous3Setoid G A) ω₂ := by
  rw [monoidal_equiv_iff_cohomologous3 G A ω₁ ω₂]
  constructor
  · intro h
    exact Quotient.sound h
  · intro h
    exact Quotient.exact h

end Classification
/-- EGNO Proposition 1.7.1 (i): monoidal natural transformations between the monoidal
structures defined by `μ` and `μ'` exist iff `μ` and `μ'` are cohomologous as 2-cochains. -/
theorem Proposition_1_7_1_i (G : Type u) [Group G] (A : Type v) [CommGroup A]
    (μ μ' : Cochain2 G A) :
    (∃ η : Cochain1 G A, IsMonoidalNatTransData G A μ μ' η) ↔
    Cohomologous2 G A μ μ' :=
  monoidalNatTrans_iff_cohomologous2 G A μ μ'

/-- EGNO Proposition 1.7.1 (ii): monoidal natural isomorphisms exist iff `μ` and `μ'` are
cohomologous as 2-cochains. -/
theorem Proposition_1_7_1_ii (G : Type u) [Group G] (A : Type v) [CommGroup A]
    (μ μ' : Cochain2 G A) :
    (∃ η : Cochain1 G A, IsMonoidalNatIso G A μ μ' η) ↔
    Cohomologous2 G A μ μ' :=
  monoidal_iso_iff_cohomologous2 G A μ μ'

/-- EGNO Proposition 1.7.1 (iii): equivalence classes of monoidal structures on `Vec_G^A`
under monoidal equivalence are in bijection with `H³(G, A)`. -/
theorem Proposition_1_7_1_iii (G : Type u) [Group G] (A : Type v) [CommGroup A]
    (ω₁ ω₂ : Cochain3' G A) :
    (∃ μ : Cochain2 G A, IsMonoidalFunctorData G G A ω₁ ω₂ (MonoidHom.id G) μ) ↔
    @Quotient.mk _ (cohomologous3Setoid G A) ω₁ =
    @Quotient.mk _ (cohomologous3Setoid G A) ω₂ :=
  monoidal_structure_parametrized_by_H3 G A ω₁ ω₂
/--
[prod5_eq_one_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/MonoidalFunctorsCohomology.lean)
-/
@[path]
private lemma prod5_eq_one_iff_eq
  [CommGroup A]
  {a b c d e : A} :
-- imply
  a * b * c * d⁻¹ * e⁻¹ = 1 ↔ e * d = a * b * c := by
-- proof
  apply prod5_eq_one_iff

/--
[d1_inv](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/MonoidalFunctorsCohomology.lean)
-/
@[path]
private lemma d1_inv_eq
  {G : Type u}
  [Group G]
  {A : Type v}
  [CommGroup A]
  {η : Cochain1 G A}
-- given
  (g h : G) :
-- imply
  d1 G A (fun x => (η x)⁻¹) g h = (d1 G A η g h)⁻¹ := by
-- proof
  apply d1_inv η g h

/--
[d2_inv](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/MonoidalFunctorsCohomology.lean)
-/
@[path]
private lemma d2_inv_eq
  {G : Type u}
  [Group G]
  {A : Type v}
  [CommGroup A]
  {μ : Cochain2 G A}
-- given
  (g h l : G) :
-- imply
  d2 G A (fun x y => (μ x y)⁻¹) g h l = (d2 G A μ g h l)⁻¹ := by
-- proof
  apply d2_inv μ g h l

/--
[isCocycle3_iff_cocycleCond](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/MonoidalFunctorsCohomology.lean)
-/
@[path]
private lemma isCocycle3_iff_cocycleCond_eq
  {G : Type u}
  [Group G]
  {A : Type v}
  [CommGroup A]
  {ω : Cochain3' G A} :
-- imply
  IsCocycle3 G A ω ↔ ∀ g₁ g₂ g₃ g₄ : G, ω (g₁ * g₂) g₃ g₄ * ω g₁ g₂ (g₃ * g₄) = ω g₁ g₂ g₃ * ω g₁ (g₂ * g₃) g₄ * ω g₂ g₃ g₄ := by
-- proof
  apply isCocycle3_iff_cocycleCond G A ω

/--
[isMonoidalFunctorData_id](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/MonoidalFunctorsCohomology.lean)
-/
@[path]
private lemma isMonoidalFunctorData_id_eq
  {G : Type u}
  [Group G]
  {A : Type v}
  [CommGroup A]
  {ω : Cochain3' G A} :
-- imply
  IsMonoidalFunctorData G G A ω ω (MonoidHom.id G) (fun _ _ => 1) := by
-- proof
  apply isMonoidalFunctorData_id G A ω

/--
[isMonoidalFunctorData_comp](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/MonoidalFunctorsCohomology.lean)
-/
@[path]
private lemma isMonoidalFunctorData_comp_eq
  {G₁ G₂ G₃ : Type u}
  [Group G₁]
  [Group G₂]
  [Group G₃]
  {A : Type v}
  [CommGroup A]
  {ω₁ : Cochain3' G₁ A}
  {ω₂ : Cochain3' G₂ A}
  {ω₃ : Cochain3' G₃ A}
  {f₁ : G₁ →* G₂}
  {f₂ : G₂ →* G₃}
  {μ₁ : Cochain2 G₁ A}
  {μ₂ : Cochain2 G₂ A}
-- given
  (h₁ : IsMonoidalFunctorData G₁ G₂ A ω₁ ω₂ f₁ μ₁)
  (h₂ : IsMonoidalFunctorData G₂ G₃ A ω₂ ω₃ f₂ μ₂) :
-- imply
  IsMonoidalFunctorData G₁ G₃ A ω₁ ω₃ (f₂.comp f₁) (compCochain2 f₁ μ₁ μ₂) := by
-- proof
  apply isMonoidalFunctorData_comp h₁ h₂


-- created on 2026-10-23
