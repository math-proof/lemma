module
public import Class.HasSymplecticHypersurface.FunctionNat.Type.DifferentialFormSpace.SymplecticManifold
public import Structure.v1.Atlas.GeometryOfManifolds.code.DifferentialForms
public import Structure.v1.Atlas.GeometryOfManifolds.code.SymplecticManifolds
public import Structure.GraphSetup.DFSMorphism_VF_P_VF₁.DFSMorphism_VF_P_VF₂.DFSMorphism_VF₁_VF₂.DFSMorphism_VF₁_VF_P.Nat.Nat.EqDimM₁DimM₂.All_EqPullback_Pullback.All_EqPullbackS
public import Def.v1.Atlas.GeometryOfManifolds.code.HodgeTheory.Part12
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Theorem.Real.Atlas.v1.GeometryOfManifolds.code.AdvancedKahler
public import Theorem.Real.Atlas.v1.GeometryOfManifolds.code.HodgeTheory
public import Def.v1.Atlas.GeometryOfManifolds.code.LefschetzPencils
public import Class.IsOriented.FunctionNat.Type.DifferentialFormSpace
public import Structure.LefschetzFibration.DFSMorphism_VF_M_VF_B2.DFSMorphism_VF_F_VF_M.Nat.EqDimOrientM4.EqDimOrientB2.All_HasLocalQuadraticModel
public import Structure.VanishingCycle.DFSMorphism_VF_S_VF_F.Nat
public import Structure.MonodromyRep.Nat.FunctionFinNumSingularFibersDFSMorphism_VF_F.FunctionFinNumSingularFibersDFSMorphism_VF_F.All_EqPullbackDehnTwistInv_PullbackDehnTwist.All_EqPullbackDehnTwist_PullbackDehnTwistInv
public import Structure.FiberClassNonzero.Any_AndEqDInst_M_0NePullbackGenericFiberInclusionLf
public import Class.IsBlowup.FunctionNat.Type.FunctionNat.Type.DifferentialFormSpace.DifferentialFormSpace.SymplecticManifold
@[expose] public section
open DifferentialFormSpace


/-- The differential-form space admits a **Lefschetz fibration to $S^2$**: there exist
form spaces for a 2-dimensional base $B$ and a fiber $F$, orientations on both
total space and base, a `LefschetzFibration` between them, and a symplectic 2-form
on $B$ which is closed, non-degenerate, and non-exact (modeling the $S^2$ symplectic
form). -/
class AdmitsLefschetzFibration
    {Ω : ℕ → Type*} {VF : Type*}
    [inst : DifferentialFormSpace Ω VF] : Prop where
  exists_fibration :
    ∃ (Ω_B : ℕ → Type*) (VF_B : Type*) (inst_B : DifferentialFormSpace Ω_B VF_B)
      (Ω_F : ℕ → Type*) (VF_F : Type*) (inst_F : DifferentialFormSpace Ω_F VF_F)
      (_orientM : @IsOriented Ω VF inst) (_orientB : @IsOriented Ω_B VF_B inst_B)
      (_lf : @LefschetzFibration Ω VF Ω_B VF_B Ω_F VF_F inst inst_B inst_F _orientM _orientB),

      ∃ (ωB : Ω_B 2),
        inst_B.d ωB = 0 ∧
        Function.Injective (fun (X : VF_B) => inst_B.ι X ωB) ∧

        ¬ (∃ (β : Ω_B 1), inst_B.d β = ωB)
