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
@[expose] public section
open DifferentialFormSpace


/-- **Symplectic sum (existence).**

Given two symplectic manifolds $(M_1, \omega_1)$, $(M_2, \omega_2)$ and a common
codimension-2 symplectic submanifold $Q$ with inclusions pulling back the ambient
symplectic forms to $\omega_Q$, there exists a new symplectic manifold $R$ with
embeddings $j_k : M_k \hookrightarrow R$ such that $j_k^*\omega_R = \omega_k$.
Moreover $R$ admits a closed 2-form $\eta$ that is exact on each $M_k$ but not on
$R$, witnessing a new cohomology class created by the sum. -/
class IsFinitelyPresented (G : Type*) [Group G] : Prop where
  has_finite_presentation : ∃ (n m : ℕ) (f : FreeGroup (Fin n) →* G),
    Function.Surjective f ∧
    ∃ (rels : Fin m → FreeGroup (Fin n)),
      MonoidHom.ker f = Subgroup.normalClosure (Set.range rels)
