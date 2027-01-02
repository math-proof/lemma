import Mathlib
import Initialize.Tactic.Attr.Basic
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Functor.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Structure.v1.Atlas.TensorCategories.code.QuasiTensorFunctor.Part3
import Lemma.Category.Atlas.v1.TensorCategories.code.QuasiTensorFunctor
import Abbrev.v1.Atlas.TensorCategories.code.QuasiBialgebra
import Def.Prop1364.TypeMax.Type.Type
open CategoryTheory Category
open scoped TensorProduct
open TensorCategories


/--
[Prop1364.GaugeEquiv.equivalence](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/Proposition_1_36_4.lean)
-/
lemma Prop1364.GaugeEquiv.equivalence
  {R H : Type u} [CommSemiring R] [Semiring H] [Bialgebra R H] :
-- imply
  Equivalence (Prop1364.GaugeEquiv (R := R) (H := H)) :=
-- proof
  ⟨Prop1364.GaugeEquiv.refl, Prop1364.GaugeEquiv.symm, Prop1364.GaugeEquiv.trans⟩

/--
[isMonoidal_inv_of_isMonoidal_hom](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/Proposition_1_36_4.lean)
-/
@[path]
private lemma isMonoidal_inv_of_isMonoidal_hom_eq
  [Category C] [MonoidalCategory C]
  [Category D] [MonoidalCategory D]
  {F G : C ⥤ D}
  {l₁ : F.LaxMonoidal}
  {l₂ : G.LaxMonoidal}
  {α : F ≅ G}
-- given
  (h₀ : α.hom.IsMonoidal) :
-- imply
  α.inv.IsMonoidal :=
-- proof
  isMonoidal_inv_of_isMonoidal_hom α h₀

/--
[isMonoidal_comp_of_isMonoidal](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/Proposition_1_36_4.lean)
-/
@[path]
private lemma isMonoidal_comp_of_isMonoidal_eq
  [Category C] [MonoidalCategory C]
  [Category D] [MonoidalCategory D]
  {F G H : C ⥤ D}
  {l₁ : F.LaxMonoidal}
  {l₂ : G.LaxMonoidal}
  {l₃ : H.LaxMonoidal}
  {α : F ⟶ G}
  {β : G ⟶ H}
-- given
  (h₀ : α.IsMonoidal)
  (h₁ : β.IsMonoidal) :
-- imply
  (α ≫ β).IsMonoidal :=
-- proof
  isMonoidal_comp_of_isMonoidal α β h₀ h₁

/--
[Prop1364.GaugeEquiv.refl](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/Proposition_1_36_4.lean)
-/
@[path]
private lemma refl_eq
  {R H : Type u} [CommSemiring R] [Semiring H] [Bialgebra R H]
  {J : (H ⊗[R] H)ˣ} :
-- imply
  Prop1364.GaugeEquiv J J := by
-- proof
  apply Prop1364.GaugeEquiv.refl J

/--
[Prop1364.GaugeEquiv.symm](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/Proposition_1_36_4.lean)
-/
@[path]
private lemma symm_eq
  {R H : Type u} [CommSemiring R] [Semiring H] [Bialgebra R H]
  {J₁ J₂ : (H ⊗[R] H)ˣ}
-- given
  (h : Prop1364.GaugeEquiv J₁ J₂) :
-- imply
  Prop1364.GaugeEquiv J₂ J₁ :=
-- proof
  h.symm

/--
[Prop1364.GaugeEquiv.trans](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/Proposition_1_36_4.lean)
-/
@[path]
private lemma trans_eq
  {R H : Type u} [CommSemiring R] [Semiring H] [Bialgebra R H]
  {J₁ J₂ J₃ : (H ⊗[R] H)ˣ}
-- given
  (h₁₂ : Prop1364.GaugeEquiv J₁ J₂)
  (h₂₃ : Prop1364.GaugeEquiv J₂ J₃) :
-- imply
  Prop1364.GaugeEquiv J₁ J₃ :=
-- proof
  h₁₂.trans h₂₃

/--
[Prop1364.FiberFunctorMonoidalIsomorphic.refl](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/Proposition_1_36_4.lean)
-/
@[path]
private lemma refl_eq_2
  {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C]
  {F : FiberFunctor k C} :
-- imply
  Prop1364.FiberFunctorMonoidalIsomorphic F F := by
-- proof
  apply Prop1364.FiberFunctorMonoidalIsomorphic.refl F

/--
[Prop1364.FiberFunctorMonoidalIsomorphic.symm](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/Proposition_1_36_4.lean)
-/
@[path]
private lemma symm_eq_2
  {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C]
  {F₁ F₂ : FiberFunctor k C}
-- given
  (h : Prop1364.FiberFunctorMonoidalIsomorphic F₁ F₂) :
-- imply
  Prop1364.FiberFunctorMonoidalIsomorphic F₂ F₁ :=
-- proof
  h.symm

/--
[Prop1364.FiberFunctorMonoidalIsomorphic.trans](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/Proposition_1_36_4.lean)
-/
@[path]
private lemma trans_eq_2
  {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C]
  {F₁ F₂ F₃ : FiberFunctor k C}
-- given
  (h₁₂ : Prop1364.FiberFunctorMonoidalIsomorphic F₁ F₂)
  (h₂₃ : Prop1364.FiberFunctorMonoidalIsomorphic F₂ F₃) :
-- imply
  Prop1364.FiberFunctorMonoidalIsomorphic F₁ F₃ :=
-- proof
  h₁₂.trans h₂₃

/--
[Prop1364.FiberFunctorMonoidalIsomorphic.equivalence](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/Proposition_1_36_4.lean)
-/
@[path]
private lemma equivalence_eq_2
  {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C] :
-- imply
  Equivalence (Prop1364.FiberFunctorMonoidalIsomorphic (k := k) (C := C)) :=
-- proof
  Prop1364.FiberFunctorMonoidalIsomorphic.equivalence


-- created on 2026-10-23
-- updated on 2027-01-02
