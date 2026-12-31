module
public import Def.v1.Atlas.LieGroups.code.HCBimoduleProjectives.Part2
public import Lemma.Fin.All_Eq.of.All_Eq.All_Eq_RightAction.All_Eq_RightAction.All_Any_Eq_Sum_RightAction
public import Theorem.Int.IsInQPlus0
public import Theorem.Int.WeightLE.of.BruhatLE
public import Theorem.Int.Level1.ne.Top
public import Theorem.Int.FGUeaIotaRange
public import Def.v1.Atlas.LieGroups.code.CategoryO.Part3
public import Def.v1.Atlas.LieGroups.code.CategoryOII.Part3
public import Def.v1.Atlas.LieGroups.code.JantzenFiltration.Part2
public import Def.v1.Atlas.LieGroups.code.DufloJoseph.Part8
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Analysis.Complex.Basic
public import Def.v1.Atlas.LieGroups.code.BernsteinGelfandEquivalence.Part3
public import Structure.v1.Atlas.LieGroups.code.VermaModules.Part2
public import Structure.HasInfinitesimalCharacter.FunctionUniversalEnvelopingAlgebra.All_EqUeaActionΙ.All_EqUeaAction


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/BernsteinGelfandEquivalence.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
noncomputable section

open TensorProduct TriangularDecomposition

universe u_R u_g u_mod

attribute [instance] LieModuleObj.instAddCommGroup LieModuleObj.instModule
  LieModuleObj.instLieRingModule LieModuleObj.instLieModule

variable {R : Type u_R} [CommRing R]

variable {g : Type u_g} [LieRing g] [LieAlgebra R g]

noncomputable def vermaHasInfinitesimalCharacter
    {R : Type u_R} [CommRing R] {g : Type u_g} [LieRing g] [LieAlgebra R g]
    (D : TriangularDecomposition R g) (wg : WeylGroupData D)
    (M : Type u_mod) [AddCommGroup M] [Module R M]
    [LieRingModule g M] [LieModule R g M]
    (wt : D.𝔥 →ₗ[R] R) (hM : IsVermaModule D M wt) :
    HasInfinitesimalCharacter (R := R) (𝔤 := g) M (evalHC D wg (wt + wg.ρ)) where
  ueaAction := UniversalEnvelopingAlgebra.lift R (LieModule.toEnd R g M)
  compat := fun x m => by
    simp
  center_acts_by_scalar := fun _z _m => by
    -- upstream gap: the Harish-Chandra infinitesimal character of a Verma module
    -- (center of `U(g)` acts by the highest weight) is not constructed upstream.
    sorry

theorem vermaCarrier_central_character
    {R : Type u_R} [CommRing R] {g : Type u_g} [LieRing g] [LieAlgebra R g]
    {D : TriangularDecomposition R g}
    (wg : WeylGroupData D)
    (wt : D.𝔥 →ₗ[R] R)
    (z : ↥(Subalgebra.center R (UniversalEnvelopingAlgebra R g)))
    (m : VermaCarrier D wt) :
    (UniversalEnvelopingAlgebra.lift R (LieModule.toEnd R g (VermaCarrier D wt)))
      (z : UniversalEnvelopingAlgebra R g) m = (evalHC D wg (wt + wg.ρ)) z • m := by


  have hvm : Nonempty (IsVermaModule D (VermaCarrier D wt) wt) :=
    (verma_module_exists (R := R) (𝔤 := g) D wt).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  obtain ⟨hIsVerma⟩ := hvm
  have hic := vermaHasInfinitesimalCharacter D wg (VermaCarrier D wt) wt hIsVerma

  exact (vermaHasInfinitesimalCharacter D wg (VermaCarrier D wt) wt hIsVerma).center_acts_by_scalar z m

theorem homFinBimodule_vermaCarrier_isHC
    {R : Type u_R} [CommRing R] {g : Type u_g} [LieRing g] [LieAlgebra R g]
    [Module.Finite R g] {D : TriangularDecomposition R g}
    (wt : D.𝔥 →ₗ[R] R)
    (N : Type u_mod) [AddCommGroup N] [Module R N] [LieRingModule g N] [LieModule R g N] :
    IsHarishChandraBimodule (HomFinBimodule (R := R) (𝔤 := g) (VermaCarrier D wt) N) := by
  constructor

  intro ⟨T, hT⟩


  obtain ⟨S, hfin, hT_mem, hstab⟩ := hT

  have hS_sub_HomFin : ∀ f : VermaCarrier D wt →ₗ[R] N, f ∈ S → f ∈ HomFin (R := R) (𝔤 := g) (VermaCarrier D wt) N := by
    intro f hf
    exact ⟨S, hfin, hf, hstab⟩

  let M := HomFinBimodule (R := R) (𝔤 := g) (VermaCarrier D wt) N
  letI : AddCommGroup M.carrier := M.instAddCommGroup
  letI : Module R M.carrier := M.instModule
  let S' : Submodule R M.carrier :=
    S.comap (HomFin (R := R) (𝔤 := g) (VermaCarrier D wt) N).subtype
  letI : AddCommMonoid ↥S' := Submodule.addCommMonoid S'
  letI : AddCommGroup ↥S' := Submodule.addCommGroup S'
  letI : Module R ↥S' := Submodule.module S'
  refine ⟨S', ?_, ?_, ?_⟩
  ·


    haveI : Module.Finite R S := hfin


    let e : S' →ₗ[R] S :=
      { toFun := fun ⟨⟨f, hf_homfin⟩, hf_S⟩ => ⟨f, hf_S⟩
        map_add' := fun _ _ => by ext; rfl
        map_smul' := fun _ _ => by ext; rfl }
    have he_inj : Function.Injective e := by
      rintro ⟨⟨f₁, _⟩, _⟩ ⟨⟨f₂, _⟩, _⟩ h
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun g : S => (g : VermaCarrier D wt →ₗ[R] N)) h
    have he_surj : Function.Surjective e := fun ⟨f, hf_S⟩ =>
      ⟨⟨⟨f, hS_sub_HomFin f hf_S⟩, hf_S⟩, rfl⟩
    exact Module.Finite.equiv (LinearEquiv.ofBijective e ⟨he_inj, he_surj⟩).symm
  ·
    show T ∈ S
    exact hT_mem
  ·
    intro x ⟨f, hf_homfin⟩ hf_S'

    show ((HomFinBimodule (R := R) (𝔤 := g) (VermaCarrier D wt) N).adjointAction x ⟨f, hf_homfin⟩).val ∈ S


    rw [homFinBimodule_adjointAction_val (VermaCarrier D wt) N x ⟨f, hf_homfin⟩]
    exact hstab x f hf_S'

theorem homFinBimodule_right_character
    {R : Type u_R} [CommRing R] {g : Type u_g} [LieRing g] [LieAlgebra R g]
    [Module.Finite R g] {D : TriangularDecomposition R g}
    (wg : WeylGroupData D)
    (wt : D.𝔥 →ₗ[R] R)
    (X : LieModuleObj.{u_R, u_g, u_mod} R g)
    (z : Subalgebra.center R (UniversalEnvelopingAlgebra R g))
    (m : (HomFinBimodule (R := R) (𝔤 := g) (VermaCarrier D wt) X.carrier).carrier) :
    (HomFinBimodule (R := R) (𝔤 := g) (VermaCarrier D wt) X.carrier).rightAction
      (MulOpposite.op (z : UniversalEnvelopingAlgebra R g)) m =
    (evalHC D wg (wt + wg.ρ)) z • m := by


  obtain ⟨T, hT⟩ := m
  simp only [HomFinBimodule]
  ext v


  show (T ∘ₗ (UniversalEnvelopingAlgebra.lift R (LieModule.toEnd R g (VermaCarrier D wt))) (↑z)) v =
    (evalHC D wg (wt + wg.ρ)) z • T v
  rw [LinearMap.comp_apply, vermaCarrier_central_character wg wt z v, T.map_smul]

end
