module
public import Class.v1.Atlas.TensorCategories.code.FiniteTensorCategory.Part13
public import Class.v1.Atlas.TensorCategories.code.ExactModuleCategory.Part2
@[expose] public section


namespace CategoryTheory

section

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [FiniteTensorCategory k C]
variable {C : Type u} [Category.{v} C]
variable {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [Abelian C] [EnoughProjectives C]
    [HasCategoricalFPdim C] [h : HasFPdimInequality C]
variable (K : Type u_fgm) [Field K]

/-- Every finite-dimensional `K`-module is a projective object in `FGModuleCat K`, by
transferring projectivity from `ModuleCat K` along the forgetful functor. -/
noncomputable instance fgModuleCat_projective (V : FGModuleCat.{u_fgm} K) :
    Projective V := by
  constructor
  intro E X f e he
  set F := forget₂ (FGModuleCat K) (ModuleCat K)
  haveI : Projective (F.obj V) := inferInstance
  haveI : Epi (F.map e) := Functor.map_epi F e
  obtain ⟨g, hg⟩ := Projective.factors (F.map f) (F.map e)
  haveI : F.Full := inferInstance
  obtain ⟨g', rfl⟩ := F.map_surjective g
  refine ⟨g', ?_⟩
  haveI : F.Faithful := inferInstance
  exact F.map_injective (by rw [F.map_comp, hg])

end

namespace ExactModuleCategory

namespace QuasiFrobeniusProperty

section

variable {A : Type*} [Category A] [QuasiFrobeniusProperty A]

/-- In a quasi-Frobenius category, every injective object is projective. -/
instance injective_projective (X : A) [Injective X] : Projective X :=
  injective_is_projective X

end

end QuasiFrobeniusProperty

end ExactModuleCategory

end CategoryTheory
