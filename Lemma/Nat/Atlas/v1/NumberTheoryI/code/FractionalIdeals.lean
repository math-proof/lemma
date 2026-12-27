module
public import Initialize.Tactic.Attr.Basic
public import Abbrev.Type.Type
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open nonZeroDivisors FractionalIdeal


/--
[isFractional_iff_fg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/FractionalIdeals.lean)
-/
@[path]
private lemma main
  [CommRing A]
  [IsDomain A]
  [IsNoetherianRing A]
  [Field K]
  [Algebra A K]
  [IsFractionRing A K]
  {I : Submodule A K} :
-- imply
  IsFractional A⁰ I ↔ I.FG := by
-- proof
  constructor
  ·
    intro hI
    exact FractionalIdeal.fg_of_isNoetherianRing (le_refl A⁰) ⟨I, hI⟩
  · exact FractionalIdeal.isFractional_of_fg

/--
[submodule_fg_iff_isFractional](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/FractionalIdeals.lean)
-/
@[path]
private lemma submodule_fg_iff_isFractional_path
  [CommRing A]
  [IsDomain A]
  [IsNoetherianRing A]
  [Field K]
  [Algebra A K]
  [IsFractionRing A K]
  {I : Submodule A K} :
-- imply
  I.FG ↔ IsFractional A⁰ I := by
-- proof
  constructor
  · exact FractionalIdeal.isFractional_of_fg
  ·
    intro hI
    exact FractionalIdeal.fg_of_isNoetherianRing (le_refl A⁰) ⟨I, hI⟩

/--
[ideal_coe_fractionalIdeal](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/FractionalIdeals.lean)
-/
@[path]
private lemma ideal_coe_fractionalIdeal_path
  [CommRing A]
  [IsDomain A]
  [Field K]
  [Algebra A K]
  [IsFractionRing A K]
  {I : Ideal A} :
-- imply
  ∃ J : FractionalIdeal A⁰ K, (J : Submodule A K) = IsLocalization.coeSubmodule K I :=
-- proof
  ⟨↑I, rfl⟩

/--
[fractionalIdeal_exists_eq_spanSingleton_mul](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/FractionalIdeals.lean)
-/
@[path]
private lemma fractionalIdeal_exists_eq_spanSingleton_mul_path
  [CommRing A]
  [IsDomain A]
  [Field K]
  [Algebra A K]
  [IsFractionRing A K]
  {J : FractionalIdeal A⁰ K} :
-- imply
  ∃ (a : A) (I : Ideal A), a ≠ 0 ∧ J = FractionalIdeal.spanSingleton A⁰ ((algebraMap A K a)⁻¹) * ↑I :=
-- proof
  J.exists_eq_spanSingleton_mul

/--
[Definition_2_13](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/FractionalIdeals.lean)
-/
@[path]
private lemma Definition_2_13_path
  [CommRing A]
  [IsDomain A]
  [IsNoetherianRing A]
  [Field K]
  [Algebra A K]
  [IsFractionRing A K]
  {I : Submodule A K} :
-- imply
  IsFractional A⁰ I ↔ I.FG :=
-- proof
  main

/--
[Lemma_2_14](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/FractionalIdeals.lean)
-/
@[path]
private lemma Lemma_2_14_path
  [CommRing A]
  [IsDomain A]
  [IsNoetherianRing A]
  [Field K]
  [Algebra A K]
  [IsFractionRing A K]
  {I : Submodule A K} :
-- imply
  I.FG ↔ IsFractional A⁰ I :=
-- proof
  submodule_fg_iff_isFractional_path

/--
[Corollary_2_16](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/FractionalIdeals.lean)
-/
@[path]
private lemma Corollary_2_16_path
  [CommRing A]
  [IsDomain A]
  [Field K]
  [Algebra A K]
  [IsFractionRing A K]
  {J : FractionalIdeal A⁰ K} :
-- imply
  ∃ (a : A) (I : Ideal A), a ≠ 0 ∧ J = FractionalIdeal.spanSingleton A⁰ ((algebraMap A K a)⁻¹) * ↑I :=
-- proof
  fractionalIdeal_exists_eq_spanSingleton_mul_path

/--
[fractionalIdeal_isPrincipal_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/FractionalIdeals.lean)
-/
@[path]
private lemma fractionalIdeal_isPrincipal_iff_path
  [CommRing A]
  [Field K]
  [Algebra A K]
  [IsFractionRing A K]
  {I : FractionalIdeal A⁰ K} :
-- imply
  (I : Submodule A K).IsPrincipal ↔ ∃ x : K, I = FractionalIdeal.spanSingleton A⁰ x :=
-- proof
  I.isPrincipal_iff

/--
[Definition_2_17](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/FractionalIdeals.lean)
-/
@[path]
private lemma Definition_2_17_path
  [CommRing A]
  [Field K]
  [Algebra A K]
  [IsFractionRing A K]
  {I : FractionalIdeal A⁰ K} :
-- imply
  (I : Submodule A K).IsPrincipal ↔ ∃ x : K, I = FractionalIdeal.spanSingleton A⁰ x :=
-- proof
  fractionalIdeal_isPrincipal_iff_path

/--
[mem_principalFractionalIdeal](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/FractionalIdeals.lean)
-/
@[path]
private lemma mem_principalFractionalIdeal_path
  [CommRing A]
  [Field K]
  [Algebra A K]
  [IsFractionRing A K]
  {x y : K} :
-- imply
  y ∈ principalFractionalIdeal A K x ↔ ∃ a : A, a • x = y :=
-- proof
  FractionalIdeal.mem_spanSingleton A⁰

/--
[colonIdeal_isFractional](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/FractionalIdeals.lean)
-/
@[path]
private lemma colonIdeal_isFractional_path
  [CommRing A]
  [IsDomain A]
  [IsNoetherianRing A]
  [Field K]
  [Algebra A K]
  [IsFractionRing A K]
  {I J : FractionalIdeal A⁰ K}
-- given
  (h : J ≠ 0) :
-- imply
  IsFractional A⁰ ((I : Submodule A K) / (J : Submodule A K)) :=
-- proof
  FractionalIdeal.isFractional_div_of_ne_zero h

/--
[Lemma_2_18_isFractional](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/FractionalIdeals.lean)
-/
@[path]
private lemma Lemma_2_18_isFractional_path
  [CommRing A]
  [IsDomain A]
  [IsNoetherianRing A]
  [Field K]
  [Algebra A K]
  [IsFractionRing A K]
  {I J : FractionalIdeal A⁰ K}
-- given
  (h : J ≠ 0) :
-- imply
  IsFractional A⁰ ((I : Submodule A K) / (J : Submodule A K)) :=
-- proof
  colonIdeal_isFractional_path h

/--
[colonIdeal_isFractionalIdeal](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/FractionalIdeals.lean)
-/
@[path]
private lemma colonIdeal_isFractionalIdeal_path
  [CommRing A]
  [IsDomain A]
  [IsNoetherianRing A]
  [Field K]
  [Algebra A K]
  [IsFractionRing A K]
  {I J : FractionalIdeal A⁰ K}
-- given
  (h : J ≠ 0) :
-- imply
  ∃ Q : FractionalIdeal A⁰ K, ∀ x : K, x ∈ (Q : Submodule A K) ↔ ∀ y ∈ (J : Submodule A K), x * y ∈ (I : Submodule A K) :=
-- proof
  ⟨I / J, fun _ => FractionalIdeal.mem_div_iff_of_ne_zero h⟩

/--
[Lemma_2_18](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/FractionalIdeals.lean)
-/
@[path]
private lemma Lemma_2_18_path
  [CommRing A]
  [IsDomain A]
  [IsNoetherianRing A]
  [Field K]
  [Algebra A K]
  [IsFractionRing A K]
  {I J : FractionalIdeal A⁰ K}
-- given
  (h : J ≠ 0) :
-- imply
  ∃ Q : FractionalIdeal A⁰ K, ∀ x : K, x ∈ (Q : Submodule A K) ↔ ∀ y ∈ (J : Submodule A K), x * y ∈ (I : Submodule A K) :=
-- proof
  colonIdeal_isFractionalIdeal_path h

/--
[isInvertible_iff_exists_mul_eq_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/FractionalIdeals.lean)
-/
@[path]
private lemma isInvertible_iff_exists_mul_eq_one_path
  [CommRing A]
  [IsDomain A]
  [Field K]
  [Algebra A K]
  [IsFractionRing A K]
  {I : FractionalIdeal A⁰ K} :
-- imply
  IsInvertible A K I ↔ ∃ J : FractionalIdeal A⁰ K, I * J = 1 :=
-- proof
  Iff.rfl

/--
[Definition_2_19](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/FractionalIdeals.lean)
-/
@[path]
private lemma Definition_2_19_path
  [CommRing A]
  [IsDomain A]
  [Field K]
  [Algebra A K]
  [IsFractionRing A K]
  {I : FractionalIdeal A⁰ K} :
-- imply
  IsInvertible A K I ↔ ∃ J : FractionalIdeal A⁰ K, I * J = 1 :=
-- proof
  isInvertible_iff_exists_mul_eq_one_path

/--
[isInvertible_iff_mul_inv_cancel](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/FractionalIdeals.lean)
-/
@[path]
private lemma isInvertible_iff_mul_inv_cancel_path
  [CommRing A]
  [IsDomain A]
  [Field K]
  [Algebra A K]
  [IsFractionRing A K]
  {I : FractionalIdeal A⁰ K} :
-- imply
  IsInvertible A K I ↔ I * I⁻¹ = 1 :=
-- proof
  (FractionalIdeal.mul_inv_cancel_iff K).symm

/--
[IsInvertible.inv_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/FractionalIdeals.lean)
-/
@[path]
private lemma inv_eq_path
  [CommRing A]
  [IsDomain A]
  [Field K]
  [Algebra A K]
  [IsFractionRing A K]
  {I J : FractionalIdeal A⁰ K}
-- given
  (h : I * J = 1) :
-- imply
  J = I⁻¹ :=
-- proof
  FractionalIdeal.right_inverse_eq K I J h

/--
[isInvertible_iff_isUnit](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/FractionalIdeals.lean)
-/
@[path]
private lemma isInvertible_iff_isUnit_path
  [CommRing A]
  [Field K]
  [Algebra A K]
  {I : FractionalIdeal A⁰ K} :
-- imply
  IsInvertible A K I ↔ IsUnit I :=
-- proof
  isUnit_iff_exists_inv.symm

/--
[IsInvertible.inv_unique](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/FractionalIdeals.lean)
-/
@[path]
private lemma inv_unique_path
  [CommRing A]
  [Field K]
  [Algebra A K]
  {I J J' : FractionalIdeal A⁰ K}
-- given
  (h : I * J = 1)
  (h' : I * J' = 1) :
-- imply
  J = J' := by
-- proof
  calc
    _ = J * 1 := (mul_one J).symm
    _ = J * (I * J') := by rw [h']
    _ = J * I * J' := (mul_assoc J I J').symm
    _ = I * J * J' := by rw [mul_comm J I]
    _ = 1 * J' := by rw [h]
    _ = J' := one_mul J'

/--
[isInvertible_iff_mul_inv_eq_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/FractionalIdeals.lean)
-/
@[path]
private lemma isInvertible_iff_mul_inv_eq_one_path
  [CommRing A]
  [IsDomain A]
  [Field K]
  [Algebra A K]
  [IsFractionRing A K]
  {I : FractionalIdeal A⁰ K} :
-- imply
  IsInvertible A K I ↔ I * I⁻¹ = 1 := by
-- proof
  constructor
  ·
    rintro ⟨J, hJ⟩
    have hI : I ≠ 0 := ne_zero_of_mul_eq_one I J hJ
    have hJ_le : J ≤ I⁻¹ := by
      rw [FractionalIdeal.inv_eq]
      exact (le_div_iff_of_ne_zero hI).mpr fun y hy x hx => by
        rw [mul_comm]
        refine hJ ▸ mul_mem_mul hx hy
    apply le_antisymm
    ·
      simpa only [FractionalIdeal.inv_eq] using mul_one_div_le_one
    ·
      calc
        _ = I * J := hJ.symm
        _ ≤ I * I⁻¹ := by gcongr
  ·
    exact fun h => ⟨I⁻¹, h⟩

/--
[Lemma_2_20](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/FractionalIdeals.lean)
-/
@[path]
private lemma Lemma_2_20_path
  [CommRing A]
  [IsDomain A]
  [Field K]
  [Algebra A K]
  [IsFractionRing A K]
  {I : FractionalIdeal A⁰ K} :
-- imply
  IsInvertible A K I ↔ I * I⁻¹ = 1 :=
-- proof
  isInvertible_iff_mul_inv_eq_one_path

/--
[mem_idealGroup_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/FractionalIdeals.lean)
-/
@[path]
private lemma mem_idealGroup_iff_path
  [CommRing A]
  [IsDomain A]
  [Field K]
  [Algebra A K]
  [IsFractionRing A K]
  {I : FractionalIdeal A⁰ K} :
-- imply
  IsUnit I ↔ IsInvertible A K I :=
-- proof
  (isInvertible_iff_isUnit_path (I := I)).symm

/--
[IdealClassGroup.eq_classGroup](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/FractionalIdeals.lean)
-/
@[path]
private lemma eq_classGroup_path
  [CommRing A]
  [IsDomain A] :
-- imply
  IdealClassGroup A = ClassGroup A :=
-- proof
  rfl

/--
[isFractional_iff_fg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/FractionalIdeals.lean)
-/
public abbrev isFractional_iff_fg
  [CommRing A]
  [IsDomain A]
  [IsNoetherianRing A]
  [Field K]
  [Algebra A K]
  [IsFractionRing A K]
  {I : Submodule A K} :
-- imply
  IsFractional A⁰ I ↔ I.FG :=
-- proof
  main

/--
[submodule_fg_iff_isFractional](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/FractionalIdeals.lean)
-/
public abbrev submodule_fg_iff_isFractional
  [CommRing A]
  [IsDomain A]
  [IsNoetherianRing A]
  [Field K]
  [Algebra A K]
  [IsFractionRing A K]
  {I : Submodule A K} :
-- imply
  I.FG ↔ IsFractional A⁰ I :=
-- proof
  submodule_fg_iff_isFractional_path

/--
[ideal_coe_fractionalIdeal](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/FractionalIdeals.lean)
-/
public abbrev ideal_coe_fractionalIdeal
  [CommRing A]
  [IsDomain A]
  [Field K]
  [Algebra A K]
  [IsFractionRing A K]
  {I : Ideal A} :
-- imply
  ∃ J : FractionalIdeal A⁰ K, (J : Submodule A K) = IsLocalization.coeSubmodule K I :=
-- proof
  ideal_coe_fractionalIdeal_path

/--
[fractionalIdeal_exists_eq_spanSingleton_mul](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/FractionalIdeals.lean)
-/
public abbrev fractionalIdeal_exists_eq_spanSingleton_mul
  [CommRing A]
  [IsDomain A]
  [Field K]
  [Algebra A K]
  [IsFractionRing A K]
  {J : FractionalIdeal A⁰ K} :
-- imply
  ∃ (a : A) (I : Ideal A), a ≠ 0 ∧ J = FractionalIdeal.spanSingleton A⁰ ((algebraMap A K a)⁻¹) * ↑I :=
-- proof
  fractionalIdeal_exists_eq_spanSingleton_mul_path

/--
[Definition_2_13](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/FractionalIdeals.lean)
-/
public abbrev Definition_2_13
  [CommRing A]
  [IsDomain A]
  [IsNoetherianRing A]
  [Field K]
  [Algebra A K]
  [IsFractionRing A K]
  {I : Submodule A K} :
-- imply
  IsFractional A⁰ I ↔ I.FG :=
-- proof
  Definition_2_13_path

/--
[Lemma_2_14](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/FractionalIdeals.lean)
-/
public abbrev Lemma_2_14
  [CommRing A]
  [IsDomain A]
  [IsNoetherianRing A]
  [Field K]
  [Algebra A K]
  [IsFractionRing A K]
  {I : Submodule A K} :
-- imply
  I.FG ↔ IsFractional A⁰ I :=
-- proof
  Lemma_2_14_path

/--
[Corollary_2_16](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/FractionalIdeals.lean)
-/
public abbrev Corollary_2_16
  [CommRing A]
  [IsDomain A]
  [Field K]
  [Algebra A K]
  [IsFractionRing A K]
  {J : FractionalIdeal A⁰ K} :
-- imply
  ∃ (a : A) (I : Ideal A), a ≠ 0 ∧ J = FractionalIdeal.spanSingleton A⁰ ((algebraMap A K a)⁻¹) * ↑I :=
-- proof
  Corollary_2_16_path

/--
[fractionalIdeal_isPrincipal_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/FractionalIdeals.lean)
-/
public abbrev fractionalIdeal_isPrincipal_iff
  [CommRing A]
  [Field K]
  [Algebra A K]
  [IsFractionRing A K]
  {I : FractionalIdeal A⁰ K} :
-- imply
  (I : Submodule A K).IsPrincipal ↔ ∃ x : K, I = FractionalIdeal.spanSingleton A⁰ x :=
-- proof
  fractionalIdeal_isPrincipal_iff_path

/--
[Definition_2_17](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/FractionalIdeals.lean)
-/
public abbrev Definition_2_17
  [CommRing A]
  [Field K]
  [Algebra A K]
  [IsFractionRing A K]
  {I : FractionalIdeal A⁰ K} :
-- imply
  (I : Submodule A K).IsPrincipal ↔ ∃ x : K, I = FractionalIdeal.spanSingleton A⁰ x :=
-- proof
  Definition_2_17_path

/--
[mem_principalFractionalIdeal](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/FractionalIdeals.lean)
-/
public abbrev mem_principalFractionalIdeal
  [CommRing A]
  [Field K]
  [Algebra A K]
  [IsFractionRing A K]
  {x y : K} :
-- imply
  y ∈ principalFractionalIdeal A K x ↔ ∃ a : A, a • x = y :=
-- proof
  mem_principalFractionalIdeal_path

/--
[colonIdeal_isFractional](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/FractionalIdeals.lean)
-/
public abbrev colonIdeal_isFractional
  [CommRing A]
  [IsDomain A]
  [IsNoetherianRing A]
  [Field K]
  [Algebra A K]
  [IsFractionRing A K]
  {I J : FractionalIdeal A⁰ K}
-- given
  (h : J ≠ 0) :
-- imply
  IsFractional A⁰ ((I : Submodule A K) / (J : Submodule A K)) :=
-- proof
  colonIdeal_isFractional_path h

/--
[Lemma_2_18_isFractional](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/FractionalIdeals.lean)
-/
public abbrev Lemma_2_18_isFractional
  [CommRing A]
  [IsDomain A]
  [IsNoetherianRing A]
  [Field K]
  [Algebra A K]
  [IsFractionRing A K]
  {I J : FractionalIdeal A⁰ K}
-- given
  (h : J ≠ 0) :
-- imply
  IsFractional A⁰ ((I : Submodule A K) / (J : Submodule A K)) :=
-- proof
  Lemma_2_18_isFractional_path h

/--
[colonIdeal_isFractionalIdeal](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/FractionalIdeals.lean)
-/
public abbrev colonIdeal_isFractionalIdeal
  [CommRing A]
  [IsDomain A]
  [IsNoetherianRing A]
  [Field K]
  [Algebra A K]
  [IsFractionRing A K]
  {I J : FractionalIdeal A⁰ K}
-- given
  (h : J ≠ 0) :
-- imply
  ∃ Q : FractionalIdeal A⁰ K, ∀ x : K, x ∈ (Q : Submodule A K) ↔ ∀ y ∈ (J : Submodule A K), x * y ∈ (I : Submodule A K) :=
-- proof
  colonIdeal_isFractionalIdeal_path h

/--
[Lemma_2_18](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/FractionalIdeals.lean)
-/
public abbrev Lemma_2_18
  [CommRing A]
  [IsDomain A]
  [IsNoetherianRing A]
  [Field K]
  [Algebra A K]
  [IsFractionRing A K]
  {I J : FractionalIdeal A⁰ K}
-- given
  (h : J ≠ 0) :
-- imply
  ∃ Q : FractionalIdeal A⁰ K, ∀ x : K, x ∈ (Q : Submodule A K) ↔ ∀ y ∈ (J : Submodule A K), x * y ∈ (I : Submodule A K) :=
-- proof
  Lemma_2_18_path h

/--
[isInvertible_iff_exists_mul_eq_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/FractionalIdeals.lean)
-/
public abbrev FractionalIdeal.isInvertible_iff_exists_mul_eq_one
  [CommRing A]
  [IsDomain A]
  [Field K]
  [Algebra A K]
  [IsFractionRing A K]
  {I : FractionalIdeal A⁰ K} :
-- imply
  IsInvertible A K I ↔ ∃ J : FractionalIdeal A⁰ K, I * J = 1 :=
-- proof
  isInvertible_iff_exists_mul_eq_one_path

/--
[Definition_2_19](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/FractionalIdeals.lean)
-/
public abbrev FractionalIdeal.Definition_2_19
  [CommRing A]
  [IsDomain A]
  [Field K]
  [Algebra A K]
  [IsFractionRing A K]
  {I : FractionalIdeal A⁰ K} :
-- imply
  IsInvertible A K I ↔ ∃ J : FractionalIdeal A⁰ K, I * J = 1 :=
-- proof
  Definition_2_19_path

/--
[isInvertible_iff_mul_inv_cancel](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/FractionalIdeals.lean)
-/
public abbrev FractionalIdeal.isInvertible_iff_mul_inv_cancel
  [CommRing A]
  [IsDomain A]
  [Field K]
  [Algebra A K]
  [IsFractionRing A K]
  {I : FractionalIdeal A⁰ K} :
-- imply
  IsInvertible A K I ↔ I * I⁻¹ = 1 :=
-- proof
  isInvertible_iff_mul_inv_cancel_path

/--
[IsInvertible.inv_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/FractionalIdeals.lean)
-/
public abbrev FractionalIdeal.IsInvertible.inv_eq
  [CommRing A]
  [IsDomain A]
  [Field K]
  [Algebra A K]
  [IsFractionRing A K]
  {I J : FractionalIdeal A⁰ K}
-- given
  (h : I * J = 1) :
-- imply
  J = I⁻¹ :=
-- proof
  inv_eq_path h

/--
[isInvertible_iff_isUnit](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/FractionalIdeals.lean)
-/
public abbrev FractionalIdeal.isInvertible_iff_isUnit
  [CommRing A]
  [Field K]
  [Algebra A K]
  {I : FractionalIdeal A⁰ K} :
-- imply
  IsInvertible A K I ↔ IsUnit I :=
-- proof
  isInvertible_iff_isUnit_path

/--
[IsInvertible.inv_unique](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/FractionalIdeals.lean)
-/
public abbrev FractionalIdeal.IsInvertible.inv_unique
  [CommRing A]
  [Field K]
  [Algebra A K]
  {I J J' : FractionalIdeal A⁰ K}
-- given
  (h : I * J = 1)
  (h' : I * J' = 1) :
-- imply
  J = J' :=
-- proof
  inv_unique_path h h'

/--
[isInvertible_iff_mul_inv_eq_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/FractionalIdeals.lean)
-/
public abbrev FractionalIdeal.isInvertible_iff_mul_inv_eq_one
  [CommRing A]
  [IsDomain A]
  [Field K]
  [Algebra A K]
  [IsFractionRing A K]
  {I : FractionalIdeal A⁰ K} :
-- imply
  IsInvertible A K I ↔ I * I⁻¹ = 1 :=
-- proof
  isInvertible_iff_mul_inv_eq_one_path

/--
[Lemma_2_20](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/FractionalIdeals.lean)
-/
public abbrev FractionalIdeal.Lemma_2_20
  [CommRing A]
  [IsDomain A]
  [Field K]
  [Algebra A K]
  [IsFractionRing A K]
  {I : FractionalIdeal A⁰ K} :
-- imply
  IsInvertible A K I ↔ I * I⁻¹ = 1 :=
-- proof
  Lemma_2_20_path

/--
[mem_idealGroup_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/FractionalIdeals.lean)
-/
public abbrev mem_idealGroup_iff
  [CommRing A]
  [IsDomain A]
  [Field K]
  [Algebra A K]
  [IsFractionRing A K]
  {I : FractionalIdeal A⁰ K} :
-- imply
  IsUnit I ↔ IsInvertible A K I :=
-- proof
  mem_idealGroup_iff_path

/--
[IdealClassGroup.eq_classGroup](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/FractionalIdeals.lean)
-/
public abbrev IdealClassGroup.eq_classGroup
  [CommRing A]
  [IsDomain A] :
-- imply
  IdealClassGroup A = ClassGroup A :=
-- proof
  eq_classGroup_path


-- created on 2026-10-23
-- updated on 2026-12-27
