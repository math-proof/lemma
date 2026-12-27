module
public import Instance.RigidCategory.Vec
public import Instance.Projective.Type
public import Instance.EnoughProjectives.FGModuleCat
@[expose] public section


namespace CategoryTheory

section

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [FiniteTensorCategory k C]
variable {C : Type u} [Category.{v} C]
variable {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [Abelian C] [EnoughProjectives C]
    [HasCategoricalFPdim C] [h : HasFPdimInequality C]
variable (K : Type u_fgm) [Field K]

/-- The category `FGModuleCat K` of finite-dimensional `K`-vector spaces is the prototypical
example of a finite tensor category over `K`. -/
noncomputable instance instFiniteTensorCategoryFGModuleCat :
    FiniteTensorCategory K (FGModuleCat.{u_fgm} K) where
  enoughProj := inferInstance
  homFiniteDim _ _ := inferInstance

end

end CategoryTheory
