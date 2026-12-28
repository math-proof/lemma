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
@[expose] public section
open DifferentialFormSpace


/-- **Gompf's theorem (1998).**

If $f: M^4 \to \Sigma^2$ is a Lefschetz fibration with $[F] \neq 0 \in H_2(M,\mathbb{R})$,
then $M$ carries a symplectic form $\omega_M$ whose restriction to each generic fiber
is symplectic, exhibiting the fiber as a symplectic submanifold. -/
class IsBlowup
    {Ω_M : ℕ → Type*} {VF_M : Type*}
    {Ω_Mhat : ℕ → Type*} {VF_Mhat : Type*}
    [inst_M : DifferentialFormSpace Ω_M VF_M]
    [inst_Mhat : DifferentialFormSpace Ω_Mhat VF_Mhat]
    (S : SymplecticManifold Ω_M VF_M) : Prop where
  exists_blowdown :
    ∃ (blowdown : DFSMorphism Ω_Mhat VF_Mhat Ω_M VF_M)
      (numBlowups : ℕ) (_ : 0 < numBlowups)
      (exceptionalClass : Fin numBlowups → Ω_Mhat 2),

      (∀ j, inst_Mhat.d (exceptionalClass j) = 0) ∧

      (∀ j, ¬ ∃ (β : Ω_Mhat 1), inst_Mhat.d β = exceptionalClass j) ∧

      (∀ _j : Fin numBlowups,
        HasLocalQuadraticModel (inst_M := inst_Mhat) (inst_B2 := inst_M) blowdown)
