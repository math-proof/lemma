module
public import Initialize.Tactic.Attr.Basic
public import Mathlib.CategoryTheory.Monoidal.End
public import Mathlib.CategoryTheory.Monoidal.Skeleton
public import Mathlib.CategoryTheory.Monoidal.Transport
public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
public import Mathlib.CategoryTheory.Monoidal.Free.Coherence
public import Mathlib.CategoryTheory.Monoidal.Free.Basic
public import Abbrev.v1.Atlas.TensorCategories.code.MacLaneStrictness
public import Instance.MonoidalTensoringRight
open CategoryTheory MonoidalCategory Category EGNO EGNO.MacLaneStrictness FreeMonoidalCategory


/--
[skeletal_monoidal_tensorObj_assoc](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/MacLaneStrictness.lean)
-/
@[path]
private lemma skeletal_monoidal_tensorObj_assoc_aux
  {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {X Y Z : C}
-- given
  (hC : Skeletal C) :
-- imply
  (X ⊗ Y) ⊗ Z = X ⊗ (Y ⊗ Z) :=
-- proof
  hC ⟨α_ X Y Z⟩

/--
[skeletal_monoidal_tensorUnit_left](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/MacLaneStrictness.lean)
-/
@[path]
private lemma skeletal_monoidal_tensorUnit_left_aux
  {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {X : C}
-- given
  (hC : Skeletal C) :
-- imply
  𝟙_ C ⊗ X = X :=
-- proof
  hC ⟨λ_ X⟩

/--
[skeletal_monoidal_tensorUnit_right](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/MacLaneStrictness.lean)
-/
@[path]
private lemma skeletal_monoidal_tensorUnit_right_aux
  {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {X : C}
-- given
  (hC : Skeletal C) :
-- imply
  X ⊗ 𝟙_ C = X :=
-- proof
  hC ⟨ρ_ X⟩

/--
[skeleton_tensorObj_assoc](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/MacLaneStrictness.lean)
-/
@[path]
private lemma skeleton_tensorObj_assoc_aux
  {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {X Y Z : Skeleton C} :
-- imply
  (X ⊗ Y) ⊗ Z = X ⊗ (Y ⊗ Z) :=
-- proof
  skeletal_monoidal_tensorObj_assoc_aux (skeleton_skeletal C)

/--
[skeleton_tensorUnit_left](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/MacLaneStrictness.lean)
-/
@[path]
private lemma skeleton_tensorUnit_left_aux
  {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {X : Skeleton C} :
-- imply
  𝟙_ _ ⊗ X = X :=
-- proof
  skeletal_monoidal_tensorUnit_left_aux (skeleton_skeletal C)

/--
[skeleton_tensorUnit_right](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/MacLaneStrictness.lean)
-/
@[path]
private lemma skeleton_tensorUnit_right_aux
  {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {X : Skeleton C} :
-- imply
  X ⊗ 𝟙_ _ = X :=
-- proof
  skeletal_monoidal_tensorUnit_right_aux (skeleton_skeletal C)

/--
[macLane_strictness'](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/MacLaneStrictness.lean)
-/
@[path]
private lemma main
  {C : Type u} [Category.{v} C] [MonoidalCategory C] :
-- imply
  ∃ (D : Type u) (_ : Category.{v} D) (_ : MonoidalCategory D), (∀ X Y Z : D, (X ⊗ Y) ⊗ Z = X ⊗ (Y ⊗ Z)) ∧ (∀ X : D, 𝟙_ D ⊗ X = X) ∧ (∀ X : D, X ⊗ 𝟙_ D = X) ∧ ∃ e : C ≌ D, Nonempty e.functor.Monoidal ∧ Nonempty e.inverse.Monoidal :=
-- proof
  ⟨Skeleton C, inferInstance, inferInstance,
    fun X Y Z => skeleton_tensorObj_assoc_aux (C := C) (X := X) (Y := Y) (Z := Z),
    fun X => skeleton_tensorUnit_left_aux (C := C) (X := X),
    fun X => skeleton_tensorUnit_right_aux (C := C) (X := X),
    ⟨(skeletonEquivalence C).symm, ⟨inferInstance⟩, ⟨inferInstance⟩⟩⟩


-- created on 2026-10-23
