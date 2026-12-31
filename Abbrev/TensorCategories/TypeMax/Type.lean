module
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.CategoryTheory.Monoidal.Rigid.Functor
public import Class.TensorCategories.SphericalCategory
@[expose] public section


namespace TensorCategories

open CategoryTheory MonoidalCategory MonoidalOpposite in
/-- EGNO Definition 1.1.3: the opposite monoidal category `C^op`, where the tensor product
is reversed. -/
abbrev Definition_1_1_3 (C : Type u') [Category.{v'} C] [MonoidalCategory C] : Type (max u' v') :=
  MonoidalCategory (MonoidalOpposite C)

open CategoryTheory MonoidalCategory MonoidalOpposite in
/-- EGNO Definition 1.1.3 (alias): the opposite monoidal category. -/
abbrev EGNO_Definition_1_1_3 (C : Type u') [Category.{v'} C] [MonoidalCategory C] : Type (max u' v') :=
  MonoidalCategory (MonoidalOpposite C)

open CategoryTheory MonoidalCategory MonoidalOpposite in
/-- EGNO Definition 1.1.3 (short alias): the opposite monoidal category. -/
abbrev def_1_1_3 (C : Type u') [Category.{v'} C] [MonoidalCategory C] : Type (max u' v') :=
  MonoidalCategory (MonoidalOpposite C)

open CategoryTheory MonoidalCategory Category in
/-- EGNO Definition 1.1.1 (TensorCategories namespace short alias): a monoidal category. -/
abbrev def_1_1_1 (C : Type u) [Category.{v} C] := MonoidalCategory C

open CategoryTheory MonoidalCategory Category in
/-- EGNO Definition 1.2.6 (TensorCategories namespace): a monoidal category as a sextuple
satisfying the pentagon and triangle axioms. -/
abbrev Definition_1_2_6 (C : Type u) [Category.{v} C] := MonoidalCategory C

open CategoryTheory MonoidalCategory Category in
/-- EGNO Definition 1.2.6 (TensorCategories namespace short alias). -/
abbrev def_1_2_6 (C : Type u) [Category.{v} C] := MonoidalCategory C

open CategoryTheory MonoidalCategory Limits MonoidalOpposite Opposite in
/-- Definition 1.10.11: A monoidal category `C` is rigid if every object has both a right
dual and a left dual. -/
abbrev Definition_1_10_11_RigidCategory (C : Type*) [Category C] [MonoidalCategory C] :=
  RigidCategory C

open CategoryTheory MonoidalCategory Category in
/-- Definition 1.2.6: a monoidal category is the data of a category together with a
monoidal structure (tensor product, unit, associator, unitors satisfying pentagon and
triangle). Originally named `Definition_1_2_6` with universe order `.{v₁, u₁}`. -/
abbrev Definition_1_2_6_MonoidalCategory.{v₁, u₁} (C : Type u₁) [Category.{v₁} C] := MonoidalCategory C

open CategoryTheory MonoidalCategory Category Limits in
/-- EGNO Definition 1.39.1: synonym for `SphericalCategory`. -/
abbrev def_1_39_1.{v,u} (C : Type u) [Category.{v} C] [MonoidalCategory C] [RigidCategory C] := SphericalCategory C

end TensorCategories
