module
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.AlgebraicGeometryI.code.Lec23DerivedFunctors.Part3
open CategoryTheory Category Limits Lec23


/--
[rightDerived_vanishes_on_injectives](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec23DerivedFunctors.lean)
-/
@[path]
private lemma rightDerived_vanishes_on_injectives_aux
  [Category D] [Abelian D]
  {C : Type u} [Category.{v} C] [Abelian C] [HasInjectiveResolutions C]
  {F : C ⥤ D} [F.Additive]
  {n : ℕ} {X : C} [Injective X] :
-- imply
  IsZero ((F.rightDerived (n + 1)).obj X) :=
-- proof
  Functor.isZero_rightDerived_obj_injective_succ F n X

/--
[rightDerived_effaceable](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec23DerivedFunctors.lean)
-/
@[path]
private lemma rightDerived_effaceable_aux
  [Category D] [Abelian D]
  {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
  {F : C ⥤ D} [F.Additive]
  {n : ℕ} {M : C}
-- given
  (hn : n > 0) :
-- imply
  ∃ I : C, ∃ φ : M ⟶ I, Mono φ ∧ IsZero ((F.rightDerived n).obj I) := by
-- proof
  obtain ⟨⟨J, _, f, _⟩⟩ := (inferInstance : EnoughInjectives C).presentation M
  refine ⟨J, f, ‹_›, ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  exact Functor.isZero_rightDerived_obj_injective_succ F k J

/--
[prop42_exactness_at_X1](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec23DerivedFunctors.lean)
-/
@[path]
private lemma prop42_exactness_at_X1_aux
  [Category C] [Abelian C]
  {c : ComplexShape ι}
  {S : ShortComplex (HomologicalComplex C c)}
  {i j : ι}
-- given
  (hS : S.ShortExact)
  (hij : c.Rel i j) :
-- imply
  (ShortComplex.mk (hS.δ i j hij) (HomologicalComplex.homologyMap S.f j) (ShortComplex.ShortExact.δ_comp hS i j hij)).Exact :=
-- proof
  hS.homology_exact₁ i j hij

/--
[prop42_exactness_at_X2](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec23DerivedFunctors.lean)
-/
@[path]
private lemma prop42_exactness_at_X2_aux
  [Category C] [Abelian C]
  {c : ComplexShape ι}
  {S : ShortComplex (HomologicalComplex C c)}
  {i : ι}
-- given
  (hS : S.ShortExact) :
-- imply
  (ShortComplex.mk (HomologicalComplex.homologyMap S.f i) (HomologicalComplex.homologyMap S.g i) (by rw [← HomologicalComplex.homologyMap_comp, S.zero, HomologicalComplex.homologyMap_zero])).Exact :=
-- proof
  hS.homology_exact₂ i

/--
[prop42_exactness_at_X3](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec23DerivedFunctors.lean)
-/
@[path]
private lemma prop42_exactness_at_X3_aux
  [Category C] [Abelian C]
  {c : ComplexShape ι}
  {S : ShortComplex (HomologicalComplex C c)}
  {i j : ι}
-- given
  (hS : S.ShortExact)
  (hij : c.Rel i j) :
-- imply
  (ShortComplex.mk (HomologicalComplex.homologyMap S.g i) (hS.δ i j hij) (ShortComplex.ShortExact.comp_δ hS i j hij)).Exact :=
-- proof
  hS.homology_exact₃ i j hij

/--
[injective_isAdjustedToFunctor](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec23DerivedFunctors.lean)
-/
@[path]
private lemma injective_isAdjustedToFunctor
  [Category D] [Abelian D]
  {C : Type u} [Category.{v} C] [Abelian C] [HasInjectiveResolutions C]
  {F : C ⥤ D} [F.Additive]
  {M : C} [Injective M] :
-- imply
  IsAdjustedToFunctor F M := by
-- proof
  intro i hi
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  exact Functor.isZero_rightDerived_obj_injective_succ F k M

/--
[injRes_objects_adjusted](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec23DerivedFunctors.lean)
-/
@[path]
private lemma main
  [Category D] [Abelian D]
  {C : Type u} [Category.{v} C] [Abelian C] [HasInjectiveResolutions C]
  {F : C ⥤ D} [F.Additive]
  {M : C} {I : InjectiveResolution M} {n : ℕ} :
-- imply
  IsAdjustedToFunctor F (I.cocomplex.X n) :=
-- proof
  injective_isAdjustedToFunctor (F := F) (M := I.cocomplex.X n)


-- created on 2026-10-23
