module

public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.AlgebraicGeometryI.code.CechDerivedInstantiate.Part2

public section

open CategoryTheory CategoryTheory.Limits SheafCohomology CohomologyP1 DerivedFunctorsDefs CohomologyConnection
open SheafCohomology CohomologyP1 DerivedFunctorsDefs


namespace DerivedFunctorsDefs

variable {C : Type u₀} [Category.{v₀} C] [Abelian C]
  {D : Type*} [Category D] [Abelian D]
/--
[idMorphism_η](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CechDerivedInstantiate.lean)
-/
@[simp]
lemma CohomDeltaFunctor.idMorphism_η (F : CohomDeltaFunctor C D) (n : ℕ) :
  F.idMorphism.η n = 𝟙 (F.T n) :=
  rfl
end DerivedFunctorsDefs

namespace CohomologyConnection

universe v₂ u₂

/--
[rightDerived_effaceable_at](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CechDerivedInstantiate.lean)
-/
lemma rightDerived_effaceable_at
  {C' : Type u₂}
  [Category.{v₂} C']
  [Abelian C']
  [EnoughInjectives C']
  {D' : Type*}
  [Category D']
  [Abelian D']
  {F : C' ⥤ D'}
  [F.Additive]
  {n : ℕ}
  {X : C'} :
-- imply
  ∃ (I : C') (i : X ⟶ I), Mono i ∧ IsZero ((F.rightDerived (n + 1)).obj I) := by
-- proof
  obtain ⟨pres⟩ := EnoughInjectives.presentation X
  exact ⟨pres.J, pres.f, pres.mono, F.isZero_rightDerived_obj_injective_succ n pres.J⟩

section P1Witness

/--
[p1_witness_effaceability_confirmed](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CechDerivedInstantiate.lean)
-/
lemma p1_witness_effaceability_confirmed
  {k : Type}
  [Field k]
  {n : ℤ} :
-- imply
  ∃ N : ℤ, 0 ≤ N ∧ n ≤ N ∧ Module.finrank k (SheafCohomology.H1 k N) = 0 :=
-- proof
  (mkCechToDerivedDataP1Witness k).effaceability n

/--
[p1_witness_euler_confirmed](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CechDerivedInstantiate.lean)
-/
lemma p1_witness_euler_confirmed
  {k : Type}
  [Field k]
  {n : ℤ} :
-- imply
  (Module.finrank k (SheafCohomology.H0 k n) : ℤ) - (Module.finrank k (SheafCohomology.H1 k n) : ℤ) = n + 1 :=
-- proof
  (mkCechToDerivedDataP1Witness k).euler_char n

end P1Witness

end CohomologyConnection

/--
[CohomDeltaFunctor.idMorphism_](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CechDerivedInstantiate.lean)
-/
@[path]
private lemma idMorphism__eq
  {C : Type u₀}
  [Category.{v₀} C]
  [Abelian C]
  {D : Type*}
  [Category D]
  [Abelian D]
  {F : CohomDeltaFunctor C D}
  {n : ℕ} :
-- imply
  F.idMorphism.η n = 𝟙 (F.T n) := by
-- proof
  apply CohomDeltaFunctor.idMorphism_η F n


-- created on 2026-10-23
end
