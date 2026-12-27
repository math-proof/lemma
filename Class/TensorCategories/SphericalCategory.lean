module
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Structure.v1.Atlas.TensorCategories.code.PivotalSpherical.Part2
@[expose] public section
open CategoryTheory MonoidalCategory Category Limits


namespace TensorCategories

universe w v u
variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
/-- A spherical category is a pivotal category in which the pivotal dimension of every
object equals the pivotal dimension of its dual. -/
class SphericalCategory extends PivotalCategory C where
  spherical : ∀ (V : C), pivotalDimension C V = pivotalDimension C (Vᘁ)

end TensorCategories
