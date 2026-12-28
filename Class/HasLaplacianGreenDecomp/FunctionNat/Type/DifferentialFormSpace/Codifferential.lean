module
public import Def.v1.Atlas.GeometryOfManifolds.code.KahlerManifolds.Part2
public import Theorem.Real.Atlas.v1.GeometryOfManifolds.code.KahlerManifolds
public import Def.v1.Atlas.GeometryOfManifolds.code.HodgeTheory.Part9
public import Structure.HasGreenOperatorDecomp.All_Function.All_Function.All_Eq_0.All_Eq_Add_Neg.All_Eq_Add_Neg.All_Eq.All_Eq_Add.All_Eq_Add.All_Eq_SMul.All_Eq_SMul.All_FunctionIsSobolevRegularSSob.All_FunctionIsSobolevRegularSSob.All_EqInner.All_Eq_0.All_Eq_0
public import Structure.DelbarStar.All_Function.All_EqDelbar_star_AddDelbar_starS.All_EqDelbar_star_SMul_Delbar_star
public import Structure.DelStar.All_Function.All_EqDel_star_AddDel_starS.All_EqDel_star_SMul_Del_star
@[expose] public section
open DifferentialFormSpace


/-- Typeclass packaging the existence of a Green-operator decomposition for the
Hodge Laplacian. -/
class HasLaplacianGreenDecomp
    {Ω : ℕ → Type*} {VF : Type*} [inst : DifferentialFormSpace Ω VF]
    (cod : @Codifferential Ω VF inst) where
  green_decomp : Nonempty (@HasGreenOperatorDecomp Ω VF inst (fun α => laplacian cod α))
