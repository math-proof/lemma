module
public import Def.v1.Atlas.GeometryOfManifolds.code.DifferentialForms.Part2
public import Lemma.Real.Atlas.v1.GeometryOfManifolds.code.DifferentialForms
public import Theorem.v1.Atlas.GeometryOfManifolds.code.PolynomialDFS.Part2
public import Instance.Nontrivial.PolyΩ0
public import Instance.Nontrivial.PolyΩ1
public import Lemma.Real.Atlas.v1.GeometryOfManifolds.code.PolynomialDFS
public import Lemma.MvPolynomial.Pderiv_Pderiv.eq.Pderiv_Pderiv
public import Lemma.Real.Atlas.v1.GeometryOfManifolds.code.AlmostComplexManifolds
public import Lemma.Real.Atlas.v1.GeometryOfManifolds.code.MoserDarboux
public import Lemma.Real.Atlas.v1.GeometryOfManifolds.code.FourManifoldsSW
public import Lemma.Real.Atlas.v1.GeometryOfManifolds.code.ArnoldConjecture
public import Theorem.Real.Atlas.v1.GeometryOfManifolds.code.AdvancedKahler
public import Lemma.Real.Atlas.v1.GeometryOfManifolds.code.PontrjaginObstructions
public import Theorem.Real.Atlas.v1.GeometryOfManifolds.code.HodgeTheory
public import Theorem.Real.Atlas.v1.GeometryOfManifolds.code.ChernClassProperties
public import Instance.v1.Atlas.GeometryOfManifolds.code.TrivialDFS
public import Def.v1.Atlas.GeometryOfManifolds.code.TwoDimDFS.Part3
public import Structure.v1.Atlas.GeometryOfManifolds.code.AlmostComplexManifolds.Part4
public import Def.v1.Atlas.GeometryOfManifolds.code.SymplecticLinearAlgebra.Part3
public import Theorem.Real.Atlas.v1.GeometryOfManifolds.code.SymplecticStandardBasis
public import Theorem.Real.Atlas.v1.GeometryOfManifolds.code.HamiltonianVectorFields
public import Lemma.Real.Atlas.v1.GeometryOfManifolds.code.SymplecticEvenDim
public import Theorem.v1.Atlas.GeometryOfManifolds.code.SymplecticStandardBasis
public import Def.v1.Atlas.GeometryOfManifolds.code.HamiltonianVectorFields.Part3
public import Def.v1.Atlas.GeometryOfManifolds.code.MoserDarboux.Part2
public import Structure.HasMoserFlowData.FunctionNatType.Type.DifferentialFormSpace_VF_U₀.DFSMorphism_VF_U₀_VF_MInst_U₀Inst_M.DFSMorphism_VF_X_VF_U₀Inst_XInst_U₀.FunctionNatType.Type.DifferentialFormSpace_VF_U₁.DFSMorphism_VF_U₁_VF_MInst_U₁Inst_M.DFSMorphism_VF_X_VF_U₁Inst_XInst_U₁.DFSMorphism_VF_U₀_VF_U₁Inst_U₀Inst_U₁.DFSMorphism_VF_U₁_VF_U₀Inst_U₁Inst_U₀.All_EqPullbackS.All_EqPullbackS.EqPullbackS.All_EqPullbackS.All_EqPullback_Pullback.All_EqPullback_Pullback.All_EqPullbackS
public import Def.v1.Atlas.GeometryOfManifolds.code.FourManifoldsSW.Part8
public import Class.HasH1Injectivity.FunctionNat.Type.DifferentialFormSpace.SymplecticManifold.CompactLagrangian
public import Class.HasSymplecticHypersurface.FunctionNat.Type.DifferentialFormSpace.SymplecticManifold
public import Class.v1.Atlas.GeometryOfManifolds.code.HardLefschetz
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Tactic
public import Def.v1.Atlas.GeometryOfManifolds.code.PontrjaginObstructions.Part5
public import Structure.HasFirstChernClass.FunctionFinRankH2ObsDataInt
public import Def.v1.Atlas.GeometryOfManifolds.code.HodgeTheory.Part12
public import Def.v1.Atlas.GeometryOfManifolds.code.ChernClassProperties.Part2
set_option autoImplicit false
set_option maxHeartbeats 800000


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/ClassInstances.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-- `HasPositivity` instance on degree-$0$ polynomial forms: a polynomial is positive iff it is a
positive real constant. -/
noncomputable instance polyHasPositivity : HasPositivity (PolyΩ 0) where
  IsPositive := fun (p : Polynomial ℝ) => ∃ r : ℝ, 0 < r ∧ p = Polynomial.C r
  pos_add := by
    intro a b ⟨ra, hra, ha⟩ ⟨rb, hrb, hb⟩
    exact ⟨ra + rb, add_pos hra hrb, by rw [ha, hb, map_add]⟩
  pos_smul_pos := by
    intro s a hs ⟨ra, hra, ha⟩
    exact ⟨s * ra, mul_pos hs hra, by rw [ha, Polynomial.smul_C, smul_eq_mul]⟩
  pos_nonzero := by
    intro a ⟨r, hr, ha⟩
    rw [ha]
    exact Polynomial.C_ne_zero.mpr (ne_of_gt hr)


