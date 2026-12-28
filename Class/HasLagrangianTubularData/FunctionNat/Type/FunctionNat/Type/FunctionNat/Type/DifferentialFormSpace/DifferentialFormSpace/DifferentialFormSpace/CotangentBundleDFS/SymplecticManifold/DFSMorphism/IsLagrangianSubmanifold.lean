module
public import Def.v1.Atlas.GeometryOfManifolds.code.SymplecticLinearAlgebra.Part3
public import Structure.v1.Atlas.GeometryOfManifolds.code.DifferentialForms
public import Structure.v1.Atlas.GeometryOfManifolds.code.SymplecticManifolds
public import Structure.GraphSetup.DFSMorphism_VF_P_VF₁.DFSMorphism_VF_P_VF₂.DFSMorphism_VF₁_VF₂.DFSMorphism_VF₁_VF_P.Nat.Nat.EqDimM₁DimM₂.All_EqPullback_Pullback.All_EqPullbackS
public import Theorem.Real.Atlas.v1.GeometryOfManifolds.code.SymplecticStandardBasis
public import Theorem.Real.Atlas.v1.GeometryOfManifolds.code.HamiltonianVectorFields
public import Lemma.Real.Atlas.v1.GeometryOfManifolds.code.SymplecticEvenDim
public import Theorem.v1.Atlas.GeometryOfManifolds.code.SymplecticStandardBasis
public import Def.v1.Atlas.GeometryOfManifolds.code.HamiltonianVectorFields.Part3
public import Def.v1.Atlas.GeometryOfManifolds.code.MoserDarboux.Part2
public import Structure.HasMoserFlowData.FunctionNatType.Type.DifferentialFormSpace_VF_U₀.DFSMorphism_VF_U₀_VF_MInst_U₀Inst_M.DFSMorphism_VF_X_VF_U₀Inst_XInst_U₀.FunctionNatType.Type.DifferentialFormSpace_VF_U₁.DFSMorphism_VF_U₁_VF_MInst_U₁Inst_M.DFSMorphism_VF_X_VF_U₁Inst_XInst_U₁.DFSMorphism_VF_U₀_VF_U₁Inst_U₀Inst_U₁.DFSMorphism_VF_U₁_VF_U₀Inst_U₁Inst_U₀.All_EqPullbackS.All_EqPullbackS.EqPullbackS.All_EqPullbackS.All_EqPullback_Pullback.All_EqPullback_Pullback.All_EqPullbackS
public import Def.v1.Atlas.GeometryOfManifolds.code.BlockMatrixLp
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.ODE.PicardLindelof
public import Lemma.Real.Atlas.v1.GeometryOfManifolds.code.MoserDarboux
public import Def.v1.Atlas.GeometryOfManifolds.code.WeinsteinNeighborhood.Part5
public import Class.CotangentBundleDFS.FunctionNat.Type.FunctionNat.Type.DifferentialFormSpace.DifferentialFormSpace
public import Structure.IsClosedSubmanifold.All_Any_EqPullback
public import Structure.TubularNeighborhoodGeometricData.FunctionNat.Type.DifferentialFormSpace_VF_U.DFSMorphism_VF_X_VF_UInst_XInst_U.Nat2.Nat2.EqDInst_U_0.EqDInst_U_0.InjectiveFun_ΙInst_U.InjectiveFun_ΙInst_U.FunctionNat.Type.DifferentialFormSpace_VF_V.DFSMorphism_VF_U_VF_VInst_UInst_V.DFSMorphism_VF_V_VF_UInst_VInst_U.SymplecticManifold_VF_VInst_V.DFSMorphism_VF_X_VF_VInst_XInst_V.All_EqPullback_Pullback.All_EqPullback_Pullback.EqPullback_Ω.All_EqPullbackS.DFSMorphism_VF_U_VF_TXInst_UInst_TX.DFSMorphism_VF_V_VF_MInst_VInst_M.All_EqPullbackS.All_EqPullbackS
public import Class.HasMoserInfrastructure.FunctionNatType.Type.DifferentialFormSpace.FunctionNat.Type.DifferentialFormSpace.DFSMorphism
@[expose] public section
open Module FiniteDimensional
open SymplecticLinearAlgebra
open DifferentialFormSpace


universe u_Ω u_VF
/-- All the geometric and Moser-flow data needed to prove Weinstein's Lagrangian
neighborhood theorem: a common neighborhood $U$ of $X$ with two symplectic forms
$\omega_0$ (induced from $T^*X$) and $\omega_1$ (induced from $M$), a $V$-side
neighborhood diffeomorphic to $U$ realizing $\omega_1$ as a pullback of the symplectic
form on $M$, and a Moser flow $\varphi$ on $U$ matching $\omega_1$ to $\omega_0$
that fixes $X$. -/
class HasLagrangianTubularData
    {Ω_X : ℕ → Type*} {VF_X : Type*}
    {Ω_M : ℕ → Type*} {VF_M : Type*}
    {Ω_TX : ℕ → Type*} {VF_TX : Type*}
    [inst_X : DifferentialFormSpace Ω_X VF_X]
    [inst_M : DifferentialFormSpace Ω_M VF_M]
    [inst_TX : DifferentialFormSpace Ω_TX VF_TX]
    [hCot : CotangentBundleDFS Ω_X VF_X Ω_TX VF_TX]
    (S_M : SymplecticManifold Ω_M VF_M)
    (i : DFSMorphism Ω_X VF_X Ω_M VF_M)
    (hLag : IsLagrangianSubmanifold S_M i (2 * hCot.dimX) hCot.dimX) where
  Ω_U : ℕ → Type*
  VF_U : Type*
  inst_U : DifferentialFormSpace Ω_U VF_U
  j : @DFSMorphism Ω_X VF_X Ω_U VF_U inst_X inst_U
  ω₀ : Ω_U 2
  ω₁ : Ω_U 2
  hclosed₀ : inst_U.d ω₀ = 0
  hclosed₁ : inst_U.d ω₁ = 0
  hagree : ∀ (V : VF_U), j.pullback (inst_U.ι V ω₀) = j.pullback (inst_U.ι V ω₁)
  hnd₀ : Function.Injective (fun (X : VF_U) => inst_U.ι X ω₀)
  hnd₁ : Function.Injective (fun (X : VF_U) => inst_U.ι X ω₁)
  Ω_V : ℕ → Type*
  VF_V : Type*
  inst_V : DifferentialFormSpace Ω_V VF_V
  ψ : @DFSMorphism Ω_U VF_U Ω_V VF_V inst_U inst_V
  ψ_inv : @DFSMorphism Ω_V VF_V Ω_U VF_U inst_V inst_U
  S_V : @SymplecticManifold Ω_V VF_V inst_V
  j_V : @DFSMorphism Ω_X VF_X Ω_V VF_V inst_X inst_V
  ψ_left : ∀ {p : ℕ} (α : Ω_V p), ψ_inv.pullback (ψ.pullback α) = α
  ψ_right : ∀ {p : ℕ} (α : Ω_U p), ψ.pullback (ψ_inv.pullback α) = α
  hω₁ : ψ.pullback S_V.ω = ω₁
  hψ_X : ∀ {p : ℕ} (α : Ω_V p), j.pullback (ψ.pullback α) = j_V.pullback α
  ι_U : @DFSMorphism Ω_U VF_U Ω_TX VF_TX inst_U inst_TX
  ι_V : @DFSMorphism Ω_V VF_V Ω_M VF_M inst_V inst_M
  hι_U_compat : ∀ {p : ℕ} (α : Ω_TX p), j.pullback (ι_U.pullback α) = hCot.zeroSection.pullback α
  hι_V_compat : ∀ {p : ℕ} (α : Ω_M p), j_V.pullback (ι_V.pullback α) = i.pullback α

  φ : @DFSMorphism Ω_U VF_U Ω_U VF_U inst_U inst_U
  φ_inv : @DFSMorphism Ω_U VF_U Ω_U VF_U inst_U inst_U
  hφ_pull : φ.pullback ω₁ = ω₀
  hφ_left : ∀ {p : ℕ} (α : Ω_U p), φ_inv.pullback (φ.pullback α) = α
  hφ_right : ∀ {p : ℕ} (α : Ω_U p), φ.pullback (φ_inv.pullback α) = α
  hφ_id_X : ∀ {p : ℕ} (α : Ω_U p), j.pullback (φ.pullback α) = j.pullback α
