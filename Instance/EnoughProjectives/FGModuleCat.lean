module
public import Instance.Projective.Type
@[expose] public section


namespace CategoryTheory

section

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [FiniteTensorCategory k C]
variable {C : Type u} [Category.{v} C]
variable {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [Abelian C] [EnoughProjectives C]
    [HasCategoricalFPdim C] [h : HasFPdimInequality C]
variable (K : Type u_fgm) [Field K]

/-- The category `FGModuleCat K` has enough projectives: every object is itself projective,
so it serves as its own projective presentation via the identity morphism. -/
noncomputable instance fgModuleCat_enoughProjectives :
    EnoughProjectives (FGModuleCat.{u_fgm} K) where
  presentation V := ⟨{
    p := V
    f := 𝟙 V
  }⟩

end

end CategoryTheory
