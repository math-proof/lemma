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
public import Class.AdmitsLefschetzFibration.FunctionNat.Type.DifferentialFormSpace
public import Structure.FiberSum.DFS.SymplecticManifold_VF₁.SymplecticManifold_VF₂.SymplecticManifold_VF_Q.DFSMorphism_VF_Q_VF₁.DFSMorphism_VF_Q_VF₂.EqPullback_ΩΩ.EqPullback_ΩΩ.EqAddNDim_Q1NDim_M₁.EqAddNDim_Q1NDim_M₂.Any_AndEqDInst₁_0AndEqPullback.Any_AndEqDInst₂_0AndEqPullback
public import Class.IsFinitelyPresented.Type.Group
@[expose] public section
open DifferentialFormSpace


/-- The group $G$ is the fundamental group $\pi_1$ of the compact symplectic 4-manifold
$S$: $S$ is finitely presented, admits a compatible almost complex structure, and
there is a group isomorphism $\pi_1(S) \cong G$. -/
class IsFundGroupOfSymplectic4Mfd
    {Ω : ℕ → Type*} {VF : Type*}
    [inst : DifferentialFormSpace Ω VF]
    (S : SymplecticManifold Ω VF)
    (G : Type*) [Group G] where
  fp : IsFinitelyPresented G
  has_acs : ∃ (J : AlmostComplexStr (inst := inst)), IsCompatibleACS S J
  π₁ : Type*
  grp_π₁ : Group π₁
  iso : @MulEquiv π₁ G grp_π₁.toMul _
