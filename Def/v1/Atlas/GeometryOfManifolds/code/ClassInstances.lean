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
public import Abbrev.v1.Atlas.GeometryOfManifolds.code.ClassInstances
public import Instance.Has4ManifoldTopology.E4Model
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
/-- Trivial symplectic manifold structure on the singleton differential-form scaffolding. -/
noncomputable def trivialSymplecticManifold : SymplecticManifold TrivialΩ TrivialVF where
  ω := PUnit.unit
  closed := Subsingleton.elim _ _
  nondegenerate := by
    intro a b _
    exact Subsingleton.elim a b


/-- Trivial $\mathrm{Spin}^{\mathbb{C}}$ structure on $\mathbb{R}^4$ with spinor bundles
$S^\pm = \mathbb{C}$ and zero curvature data; provides a concrete witness for the abstract API. -/
noncomputable def trivialSpinC : SpinCStructure E4Model PUnit PUnit where
  SectionsPlus := ℂ
  SectionsMinus := ℂ
  instACGPlus := inferInstance
  instModPlus := inferInstance
  instACGMinus := inferInstance
  instModMinus := inferInstance
  nontrivial_plus := inferInstance
  c₁_L := 0
  Q_eval := fun _ => 0
  c₁_pair := fun _ => 0
  metric_pairing := fun _ _ => 0
  γ_plus_to_minus := fun _ _ => 0
  γ_minus_to_plus := fun _ _ => 0
  γ_on_2forms := fun _ x => x
  γ_on_2forms_minus := fun _ _ => 0
  hodge_star := id
  hodge_star_invol := fun _ => rfl
  hodge_clifford_plus := fun _ _ => rfl
  hodge_clifford_minus := by intros; simp
  gamma_anticomm := by intros; simp [mul_zero, zero_smul]
  hermitianInnerPlus := fun z w => (z * starRingEnd ℂ w).re
  normSqPlus := fun z => (z * starRingEnd ℂ z).re
  normSq_nonneg := fun z => by rw [Complex.mul_conj]; simp [Complex.normSq_nonneg]
  normSq_zero_iff := fun z => by
    constructor
    · intro h
      have h1 : (z * starRingEnd ℂ z).re = 0 := h
      rw [Complex.mul_conj] at h1
      have h2 : Complex.normSq z = 0 := by exact_mod_cast h1
      exact Complex.normSq_eq_zero.mp h2
    · intro h
      rw [h]
      simp
  hermitian_norm_compat := fun _ => rfl
  hermitian_smul_left := fun c z w => by
    show ((c • z) * starRingEnd ℂ w).re = c * (z * starRingEnd ℂ w).re
    rw [Complex.real_smul, mul_assoc, Complex.re_ofReal_mul]

