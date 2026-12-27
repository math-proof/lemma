/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Mathlib
public import Def.v1.Atlas.LieGroups.code.CategoryO.Part3
import all Def.v1.Atlas.LieGroups.code.CategoryO
import all Def.v1.Atlas.LieGroups.code.CategoryO.Part2
import all Def.v1.Atlas.LieGroups.code.CategoryO.Part3
import all Def.v1.Atlas.LieGroups.code.HarishChandraIsomorphism
public section
open TriangularDecomposition


noncomputable section

variable (R : Type*) [CommRing R]
variable (𝔤 : Type*) [LieRing 𝔤] [LieAlgebra R 𝔤]
variable {R 𝔤}

-- Supporting proofs from Atlas VermaModules.lean and PBW.lean.
section UEASubalgHelpers

variable {R : Type*} [CommRing R]
  {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra R 𝔤]
  {Δ : TriangularDecomposition R 𝔤}
  {M : Type*} [AddCommGroup M] [Module R M]
  [LieRingModule 𝔤 M] [LieModule R 𝔤 M]

lemma ueaSubalg_mul_apply
    (u₁ u₂ : UniversalEnvelopingAlgebra R ↥Δ.𝔫_neg) (m : M) :
    (ueaSubalgAction Δ.𝔫_neg M (u₁ * u₂)) m =
    (ueaSubalgAction Δ.𝔫_neg M u₁) ((ueaSubalgAction Δ.𝔫_neg M u₂) m) := by
  change ((ueaSubalgAction Δ.𝔫_neg M).toRingHom (u₁ * u₂)) m = _
  rw [map_mul]; rfl

lemma ueaSubalg_add_apply
    (u₁ u₂ : UniversalEnvelopingAlgebra R ↥Δ.𝔫_neg) (m : M) :
    (ueaSubalgAction Δ.𝔫_neg M (u₁ + u₂)) m =
    (ueaSubalgAction Δ.𝔫_neg M u₁) m + (ueaSubalgAction Δ.𝔫_neg M u₂) m := by
  change ((ueaSubalgAction Δ.𝔫_neg M).toRingHom (u₁ + u₂)) m = _
  rw [map_add]; rfl

lemma ueaSubalg_smul_apply
    (r : R) (u₀ : UniversalEnvelopingAlgebra R ↥Δ.𝔫_neg) (m : M) :
    (ueaSubalgAction Δ.𝔫_neg M (r • u₀)) m =
    r • ((ueaSubalgAction Δ.𝔫_neg M u₀) m) := by
  have : ueaSubalgAction Δ.𝔫_neg M (r • u₀) = r • ueaSubalgAction Δ.𝔫_neg M u₀ :=
    map_smul (ueaSubalgAction Δ.𝔫_neg M) r u₀
  rw [this]; rfl

lemma ueaSubalg_one_apply (m : M) :
    (ueaSubalgAction Δ.𝔫_neg M 1) m = m := by
  change ((ueaSubalgAction Δ.𝔫_neg M).toRingHom 1) m = m
  rw [map_one]; rfl

lemma ueaSubalg_ι_apply (n : ↥Δ.𝔫_neg) (m : M) :
    (ueaSubalgAction Δ.𝔫_neg M (UniversalEnvelopingAlgebra.ι R n)) m = ⁅(n : 𝔤), m⁆ := by
  change ((UniversalEnvelopingAlgebra.lift R (LieModule.toEnd R (↥Δ.𝔫_neg) M))
    (UniversalEnvelopingAlgebra.ι R n)) m = ⁅(n : 𝔤), m⁆
  rw [UniversalEnvelopingAlgebra.lift_ι_apply, LieModule.toEnd_apply_apply]; rfl

lemma ueaSubalg_algebraMap_apply (r : R) (m : M) :
    (ueaSubalgAction Δ.𝔫_neg M (algebraMap R _ r)) m = r • m := by
  have : ueaSubalgAction Δ.𝔫_neg M (algebraMap R _ r) = algebraMap R _ r :=
    AlgHom.commutes (ueaSubalgAction Δ.𝔫_neg M) r
  rw [this, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply]; rfl

end UEASubalgHelpers

set_option maxHeartbeats 3200000 in
theorem nminus_orbit_lie_stable
    {R : Type*} [CommRing R]
    {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra R 𝔤]
    {Δ : TriangularDecomposition R 𝔤}
    {M : Type*} [AddCommGroup M] [Module R M]
    [LieRingModule 𝔤 M] [LieModule R 𝔤 M]
    {wt : Δ.𝔥 →ₗ[R] R}
    (hM : IsVermaModule Δ M wt)
    (x : 𝔤) (m : M)
    (hm : ∃ u : UniversalEnvelopingAlgebra R Δ.𝔫_neg,
      (ueaSubalgAction Δ.𝔫_neg M u) hM.highestWeightVec = m) :
    ∃ u' : UniversalEnvelopingAlgebra R Δ.𝔫_neg,
      (ueaSubalgAction Δ.𝔫_neg M u') hM.highestWeightVec = ⁅x, m⁆ := by
  obtain ⟨u, hu⟩ := hm
  subst hu
  let Φ := ueaSubalgAction Δ.𝔫_neg M
  let vhw := hM.highestWeightVec
  suffices Q : ∀ (t : TensorAlgebra R ↥Δ.𝔫_neg) (y : 𝔤) (s : M),
      (∃ u₀, (Φ u₀) vhw = s) →
      (∀ z : 𝔤, ∃ u₀, (Φ u₀) vhw = ⁅z, s⁆) →
      ∃ u₀, (Φ u₀) vhw =
        ⁅y, (Φ (UniversalEnvelopingAlgebra.mkAlgHom R ↥Δ.𝔫_neg t)) s⁆ by
    have hvhw : ∃ u₀, (Φ u₀) vhw = vhw := ⟨1, ueaSubalg_one_apply vhw⟩
    have base : ∀ (y : 𝔤), ∃ u₀, (Φ u₀) vhw = ⁅y, vhw⁆ := by
      intro y
      obtain ⟨n_neg, h, n_pos, hdecomp⟩ := Δ.decomp_exists y
      rw [hdecomp, add_lie, add_lie, hM.npos_action n_pos, hM.cartan_action h]
      simp only [add_zero]
      exact ⟨UniversalEnvelopingAlgebra.ι R n_neg + algebraMap R _ (wt h),
        by rw [ueaSubalg_add_apply, ueaSubalg_ι_apply, ueaSubalg_algebraMap_apply]⟩
    obtain ⟨t, rfl⟩ := RingCon.mkₐ_surjective (α := R) (UniversalEnvelopingAlgebra.ringCon R ↥Δ.𝔫_neg) u
    exact Q t x vhw hvhw base
  intro t
  induction t using TensorAlgebra.induction with
  | algebraMap r =>
    intro y s hs hstable
    have heq : (Φ (UniversalEnvelopingAlgebra.mkAlgHom R ↥Δ.𝔫_neg
        (algebraMap R _ r))) s = r • s := by
      have : UniversalEnvelopingAlgebra.mkAlgHom R ↥Δ.𝔫_neg
        (algebraMap R _ r) = algebraMap R _ r := AlgHom.commutes _ r
      rw [this]; exact ueaSubalg_algebraMap_apply r s
    rw [heq, lie_smul]
    obtain ⟨u', hu'⟩ := hstable y
    exact ⟨r • u', by rw [ueaSubalg_smul_apply, hu']⟩
  | ι n =>
    intro y s hs hstable
    have hι : (Φ (UniversalEnvelopingAlgebra.mkAlgHom R ↥Δ.𝔫_neg
        (TensorAlgebra.ι R n))) s = ⁅(n : 𝔤), s⁆ :=
      ueaSubalg_ι_apply n s
    rw [hι, leibniz_lie]
    obtain ⟨u₁, hu₁⟩ := hstable ⁅y, (n : 𝔤)⁆
    obtain ⟨u₂, hu₂⟩ := hstable y
    exact ⟨u₁ + UniversalEnvelopingAlgebra.ι R n * u₂,
      by rw [ueaSubalg_add_apply, ueaSubalg_mul_apply, ueaSubalg_ι_apply, hu₁, hu₂]⟩
  | add a b iha ihb =>
    intro y s hs hstable
    have hadd : (Φ (UniversalEnvelopingAlgebra.mkAlgHom R ↥Δ.𝔫_neg
        (a + b))) s =
      (Φ (UniversalEnvelopingAlgebra.mkAlgHom R ↥Δ.𝔫_neg a)) s +
      (Φ (UniversalEnvelopingAlgebra.mkAlgHom R ↥Δ.𝔫_neg b)) s := by
      show (ueaSubalgAction Δ.𝔫_neg M _) s = _
      rw [map_add]; exact ueaSubalg_add_apply _ _ s
    rw [hadd, lie_add]
    obtain ⟨u₁, hu₁⟩ := iha y s hs hstable
    obtain ⟨u₂, hu₂⟩ := ihb y s hs hstable
    exact ⟨u₁ + u₂, by rw [ueaSubalg_add_apply, hu₁, hu₂]⟩
  | mul a b iha ihb =>
    intro y s hs hstable
    have hmul : (Φ (UniversalEnvelopingAlgebra.mkAlgHom R ↥Δ.𝔫_neg
        (a * b))) s =
      (Φ (UniversalEnvelopingAlgebra.mkAlgHom R ↥Δ.𝔫_neg a))
        ((Φ (UniversalEnvelopingAlgebra.mkAlgHom R ↥Δ.𝔫_neg b)) s) := by
      show (ueaSubalgAction Δ.𝔫_neg M _) s = _
      rw [map_mul]; exact ueaSubalg_mul_apply _ _ s
    rw [hmul]
    set s' := (Φ (UniversalEnvelopingAlgebra.mkAlgHom R ↥Δ.𝔫_neg b)) s
    have hs' : ∃ u₀, (Φ u₀) vhw = s' := by
      obtain ⟨u_s, hu_s⟩ := hs
      let mkb : UniversalEnvelopingAlgebra R ↥Δ.𝔫_neg :=
        UniversalEnvelopingAlgebra.mkAlgHom R ↥Δ.𝔫_neg b
      exact ⟨mkb * u_s, by rw [ueaSubalg_mul_apply, hu_s]⟩
    have hstable' : ∀ z : 𝔤, ∃ u₀, (Φ u₀) vhw = ⁅z, s'⁆ :=
      fun z => ihb z s hs hstable
    exact iha y s' hs' hstable'

theorem pbw_verma_surjective
    {R : Type*} [CommRing R]
    {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra R 𝔤]
    {Δ : TriangularDecomposition R 𝔤}
    {M : Type*} [AddCommGroup M] [Module R M]
    [LieRingModule 𝔤 M] [LieModule R 𝔤 M]
    {wt : Δ.𝔥 →ₗ[R] R}
    (hM : IsVermaModule Δ M wt) :
    letI := instModuleUEASubalg Δ.𝔫_neg M
    Function.Surjective
      (LinearMap.toSpanSingleton (UniversalEnvelopingAlgebra R Δ.𝔫_neg) M
        hM.highestWeightVec) := by
  letI := instModuleUEASubalg Δ.𝔫_neg M
  intro m
  set S : Set M := {m : M | ∃ u : UniversalEnvelopingAlgebra R Δ.𝔫_neg,
    (ueaSubalgAction Δ.𝔫_neg M u) hM.highestWeightVec = m} with hS_def
  have hS_add : ∀ a b : M, a ∈ S → b ∈ S → a + b ∈ S := by
    rintro a b ⟨u₁, rfl⟩ ⟨u₂, rfl⟩
    exact ⟨u₁ + u₂, by simp [map_add, LinearMap.add_apply]⟩
  have hS_zero : (0 : M) ∈ S := ⟨0, by simp [map_zero, LinearMap.zero_apply]⟩
  have hS_smul : ∀ (r : R) (a : M), a ∈ S → r • a ∈ S := by
    rintro r _ ⟨u, rfl⟩
    exact ⟨r • u, by simp [map_smul, LinearMap.smul_apply]⟩
  have hS_lie : ∀ (x : 𝔤) (a : M), a ∈ S → ⁅x, a⁆ ∈ S :=
    fun x a ha => nminus_orbit_lie_stable hM x a ha
  set N : LieSubmodule R 𝔤 M := {
    carrier := S
    add_mem' := fun ha hb => hS_add _ _ ha hb
    zero_mem' := hS_zero
    smul_mem' := fun r _ hx => hS_smul r _ hx
    lie_mem := fun {x a} ha => hS_lie x a ha
  } with hN_def
  have hvlam : hM.highestWeightVec ∈ N :=
    ⟨1, by simp [map_one]⟩
  have htop : N = ⊤ := by
    rw [eq_top_iff, ← hM.generates]
    exact LieSubmodule.lieSpan_le.mpr (Set.singleton_subset_iff.mpr hvlam)
  have hm : m ∈ N := htop ▸ trivial
  obtain ⟨u, hu⟩ : m ∈ S := hm
  exact ⟨u, hu⟩

-- Unproved in Atlas 8b1ad964098, VermaModules.lean, line 897.
private theorem pbw_nminus_singular_proportional
    {R : Type*} [CommRing R]
    {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra R 𝔤]
    {Δ : TriangularDecomposition R 𝔤}
    {M : Type*} [AddCommGroup M] [Module R M]
    [LieRingModule 𝔤 M] [LieModule R 𝔤 M]
    {wt : Δ.𝔥 →ₗ[R] R}
    (hM : IsVermaModule Δ M wt)
    (μ : Δ.𝔥 →ₗ[R] R)
    (u₁ u₂ : UniversalEnvelopingAlgebra R Δ.𝔫_neg)
    (hu₁_ne : (ueaSubalgAction Δ.𝔫_neg M u₁) hM.highestWeightVec ≠ 0)
    (hu₁_wt : ∀ (h : Δ.𝔥), ⁅(h : 𝔤),
      (ueaSubalgAction Δ.𝔫_neg M u₁) hM.highestWeightVec⁆ =
      μ h • (ueaSubalgAction Δ.𝔫_neg M u₁) hM.highestWeightVec)
    (hu₁_npos : ∀ (e : Δ.𝔫_pos), ⁅(e : 𝔤),
      (ueaSubalgAction Δ.𝔫_neg M u₁) hM.highestWeightVec⁆ = 0)
    (hu₂_wt : ∀ (h : Δ.𝔥), ⁅(h : 𝔤),
      (ueaSubalgAction Δ.𝔫_neg M u₂) hM.highestWeightVec⁆ =
      μ h • (ueaSubalgAction Δ.𝔫_neg M u₂) hM.highestWeightVec)
    (hu₂_npos : ∀ (e : Δ.𝔫_pos), ⁅(e : 𝔤),
      (ueaSubalgAction Δ.𝔫_neg M u₂) hM.highestWeightVec⁆ = 0) :
    ∃ (c : R), (ueaSubalgAction Δ.𝔫_neg M u₂) hM.highestWeightVec =
      c • (ueaSubalgAction Δ.𝔫_neg M u₁) hM.highestWeightVec := by
  sorry

theorem weightSpace_eq_mathlib_weightSpace {Δ : TriangularDecomposition R 𝔤}
    {M : Type*} [AddCommGroup M] [Module R M]
    [LieRingModule 𝔤 M] [LieModule R 𝔤 M]
    (μ : Δ.𝔥 →ₗ[R] R) :
    WeightSpace Δ M μ =
    (LieModule.weightSpace (R := R) (L := Δ.𝔥) M (μ ·)).toSubmodule := by
  ext m
  constructor
  · intro hm
    rw [LieSubmodule.mem_toSubmodule, LieModule.mem_weightSpace]
    intro x; exact hm x
  · intro hm
    rw [LieSubmodule.mem_toSubmodule, LieModule.mem_weightSpace] at hm
    intro h; exact hm h

-- Unproved in Atlas 8b1ad964098, VermaModules.lean, line 1007.
private theorem TriangularDecomposition.PositiveRootData.posRoots_coeff_bound
    {R : Type*} [CommRing R]
    {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra R 𝔤]
    {Δ : TriangularDecomposition R 𝔤}
    (rd : PositiveRootData Δ)
    (a b : Δ.𝔥 →ₗ[R] R) :
    ∃ (N : ℕ), ∀ (c₁ c₂ : (Δ.𝔥 →ₗ[R] R) → ℕ),
      (b - a + ∑ α ∈ rd.posRoots, (c₁ α) • α = ∑ α ∈ rd.posRoots, (c₂ α) • α) →
      ∀ α ∈ rd.posRoots, c₁ α ≤ N := by
  sorry

theorem TriangularDecomposition.PositiveRootData.cone_inter_finite
    {R : Type*} [CommRing R]
    {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra R 𝔤]
    {Δ : TriangularDecomposition R 𝔤}
    (rd : PositiveRootData Δ)
    (a b : Δ.𝔥 →ₗ[R] R) :
    ∃ (T : Finset (Δ.𝔥 →ₗ[R] R)),
      ∀ γ, (∃ (c : (Δ.𝔥 →ₗ[R] R) → ℕ), a - γ = ∑ α ∈ rd.posRoots, (c α) • α) →
           (∃ (c : (Δ.𝔥 →ₗ[R] R) → ℕ), b - γ = ∑ α ∈ rd.posRoots, (c α) • α) →
           γ ∈ T := by
  classical
  obtain ⟨N, hN⟩ := rd.posRoots_coeff_bound a b
  refine ⟨(Finset.univ : Finset ({ x // x ∈ rd.posRoots } → Fin (N + 1))).image
    (fun f => a - ∑ x ∈ rd.posRoots.attach, ((f x : ℕ) • x.1)), fun γ h₁ h₂ => ?_⟩
  obtain ⟨c₁, hc₁⟩ := h₁
  obtain ⟨c₂, hc₂⟩ := h₂
  have hγ : γ = a - ∑ α ∈ rd.posRoots, (c₁ α) • α := by
    rw [← hc₁, sub_sub_cancel]
  have hconstraint : b - a + ∑ α ∈ rd.posRoots, (c₁ α) • α =
      ∑ α ∈ rd.posRoots, (c₂ α) • α := by
    rw [hγ] at hc₂
    rw [← hc₂]
    abel
  have hbound : ∀ α ∈ rd.posRoots, c₁ α ≤ N := hN c₁ c₂ hconstraint
  rw [Finset.mem_image]
  refine ⟨fun x => ⟨c₁ x.1, Nat.lt_succ_of_le (hbound x.1 x.2)⟩, Finset.mem_univ _, ?_⟩
  rw [hγ]
  congr 1
  exact Finset.sum_attach rd.posRoots (fun α => (c₁ α) • α)

-- Unproved in Atlas 8b1ad964098, PBW.lean, line 74.
private theorem pbw_weightSpace_surjection_from_fin
    {R : Type*} [CommRing R]
    {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra R 𝔤]
    {Δ : TriangularDecomposition R 𝔤}
    {rd : PositiveRootData Δ}
    {M : Type*} [AddCommGroup M] [Module R M]
    [LieRingModule 𝔤 M] [LieModule R 𝔤 M]
    (S : Finset M)
    (hS : LieSubmodule.lieSpan R 𝔤 (S : Set M) = ⊤)
    (hS_wt : ∀ v ∈ S, ∃ wt : Δ.𝔥 →ₗ[R] R, v ∈ WeightSpace Δ M wt)
    (hbnd : ∃ (bds : Finset (Δ.𝔥 →ₗ[R] R)),
      ∀ ν ∈ weights Δ M, ∃ w ∈ bds, rd.IsInQPlus (w - ν))
    (μ : Δ.𝔥 →ₗ[R] R)
    (hμ : WeightSpace Δ M μ ≠ ⊥) :
    ∃ (n : ℕ) (φ : (Fin n → R) →ₗ[R] (WeightSpace Δ M μ)),
      Function.Surjective φ := by
  sorry

theorem pbw_weightSpace_moduleFinite
    {R : Type*} [CommRing R]
    {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra R 𝔤]
    {Δ : TriangularDecomposition R 𝔤}
    {rd : PositiveRootData Δ}
    {M : Type*} [AddCommGroup M] [Module R M]
    [LieRingModule 𝔤 M] [LieModule R 𝔤 M]
    (S : Finset M)
    (hS : LieSubmodule.lieSpan R 𝔤 (S : Set M) = ⊤)
    (hS_wt : ∀ v ∈ S, ∃ wt : Δ.𝔥 →ₗ[R] R, v ∈ WeightSpace Δ M wt)
    (hbnd : ∃ (bds : Finset (Δ.𝔥 →ₗ[R] R)),
      ∀ ν ∈ weights Δ M, ∃ w ∈ bds, rd.IsInQPlus (w - ν))
    (μ : Δ.𝔥 →ₗ[R] R)
    (hμ : WeightSpace Δ M μ ≠ ⊥) :
    Module.Finite R (WeightSpace Δ M μ) := by
  obtain ⟨n, φ, hφ⟩ := pbw_weightSpace_surjection_from_fin S hS hS_wt hbnd μ hμ
  exact Module.Finite.of_surjective φ hφ

theorem pbw_weightSpace_spanFinite_axiom
    {R : Type*} [CommRing R]
    {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra R 𝔤]
    {Δ : TriangularDecomposition R 𝔤}
    {rd : PositiveRootData Δ}
    {M : Type*} [AddCommGroup M] [Module R M]
    [LieRingModule 𝔤 M] [LieModule R 𝔤 M]
    (S : Finset M)
    (hS : LieSubmodule.lieSpan R 𝔤 (S : Set M) = ⊤)
    (hS_wt : ∀ v ∈ S, ∃ wt : Δ.𝔥 →ₗ[R] R, v ∈ WeightSpace Δ M wt)
    (hbnd : ∃ (bds : Finset (Δ.𝔥 →ₗ[R] R)),
      ∀ ν ∈ weights Δ M, ∃ w ∈ bds, rd.IsInQPlus (w - ν))
    (μ : Δ.𝔥 →ₗ[R] R)
    (hμ : WeightSpace Δ M μ ≠ ⊥) :
    ∃ (T : Finset (WeightSpace Δ M μ)),
      Submodule.span R (T : Set (WeightSpace Δ M μ)) = ⊤ := by
  have hfin := pbw_weightSpace_moduleFinite S hS hS_wt hbnd μ hμ
  exact hfin.fg_top

theorem pbw_weightSpace_spanFinite
    {R : Type*} [CommRing R]
    {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra R 𝔤]
    {Δ : TriangularDecomposition R 𝔤}
    {rd : PositiveRootData Δ}
    {M : Type*} [AddCommGroup M] [Module R M]
    [LieRingModule 𝔤 M] [LieModule R 𝔤 M]
    (S : Finset M)
    (hS : LieSubmodule.lieSpan R 𝔤 (S : Set M) = ⊤)
    (hS_wt : ∀ v ∈ S, ∃ wt : Δ.𝔥 →ₗ[R] R, v ∈ WeightSpace Δ M wt)
    (hbnd : ∃ (bds : Finset (Δ.𝔥 →ₗ[R] R)),
      ∀ ν ∈ weights Δ M, ∃ w ∈ bds, rd.IsInQPlus (w - ν))
    (μ : Δ.𝔥 →ₗ[R] R) :
    ∃ (T : Finset (WeightSpace Δ M μ)),
      Submodule.span R (T : Set (WeightSpace Δ M μ)) = ⊤ := by
  by_cases hμ : WeightSpace Δ M μ = ⊥
  · refine ⟨∅, ?_⟩
    rw [Finset.coe_empty, Submodule.span_empty]
    rw [eq_comm, Submodule.eq_bot_iff]
    intro ⟨x, hx⟩
    simp only [Submodule.mem_top, true_implies]
    ext
    exact (Submodule.mem_bot R).mp (hμ ▸ hx)
  ·
    exact pbw_weightSpace_spanFinite_axiom S hS hS_wt hbnd μ hμ

/--
[PositiveRootData.IsInQPlus_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/CategoryO.lean)
-/
theorem TriangularDecomposition.PositiveRootData.IsInQPlus_zero
    {Δ : TriangularDecomposition R 𝔤}
    (rd : PositiveRootData Δ) :
    rd.IsInQPlus 0 :=
  ⟨fun _ => 0, by simp⟩

/--
[PositiveRootData.IsInQPlus_trans](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/CategoryO.lean)
-/
theorem TriangularDecomposition.PositiveRootData.IsInQPlus_trans
    {Δ : TriangularDecomposition R 𝔤}
    (rd : PositiveRootData Δ)
    (wt0 μ ν : Δ.𝔥 →ₗ[R] R)
    (h1 : rd.IsInQPlus (wt0 - μ))
    (h2 : rd.IsInQPlus (μ - ν)) :
    rd.IsInQPlus (wt0 - ν) := by
  have heq : wt0 - ν = (wt0 - μ) + (μ - ν) := by abel
  rw [heq]
  obtain ⟨c₁, hc₁⟩ := h1
  obtain ⟨c₂, hc₂⟩ := h2
  refine ⟨fun α => c₁ α + c₂ α, ?_⟩
  simp only [hc₁, hc₂, ← Finset.sum_add_distrib, add_nsmul]

section CategoryOResults

variable {Δ : TriangularDecomposition R 𝔤}
variable {rd : PositiveRootData Δ}
variable {M : Type*} [AddCommGroup M] [Module R M]
    [LieRingModule 𝔤 M] [LieModule R 𝔤 M]

/--
[PBW.weightSpace_spanFinite](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/CategoryO.lean)
-/
theorem PBW.weightSpace_spanFinite
    {Δ : TriangularDecomposition R 𝔤}
    {rd : PositiveRootData Δ}
    {M : Type*} [AddCommGroup M] [Module R M]
    [LieRingModule 𝔤 M] [LieModule R 𝔤 M]
    (S : Finset M)
    (hS : LieSubmodule.lieSpan R 𝔤 (S : Set M) = ⊤)
    (hS_wt : ∀ v ∈ S, ∃ wt : Δ.𝔥 →ₗ[R] R, v ∈ WeightSpace Δ M wt)
    (hbnd : ∃ (bds : Finset (Δ.𝔥 →ₗ[R] R)),
      ∀ ν ∈ weights Δ M, ∃ w ∈ bds, rd.IsInQPlus (w - ν))
    (μ : Δ.𝔥 →ₗ[R] R) :
    ∃ (T : Finset (WeightSpace Δ M μ)),
      Submodule.span R (T : Set (WeightSpace Δ M μ)) = ⊤ :=
  pbw_weightSpace_spanFinite S hS hS_wt hbnd μ

/--
[CategoryO.weightSpace_finiteDimensional](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/CategoryO.lean)
-/
theorem CategoryO.weightSpace_finiteDimensional
    (hM : IsCategoryO Δ rd M) (μ : Δ.𝔥 →ₗ[R] R) :
    Module.Finite R (WeightSpace Δ M μ) := by
  classical
  obtain ⟨S, hS_gen⟩ := hM.finitely_generated
  have hwd := hM.weight_decomp
  choose Ss vs hvs using (fun s => hwd s)
  let S' : Finset M := S.biUnion (fun s => (Ss s).image (fun ν => (vs s ν : M)))
  have hS'_wt : ∀ v ∈ S', ∃ wt : Δ.𝔥 →ₗ[R] R, v ∈ WeightSpace Δ M wt := by
    intro v hv
    simp only [S', Finset.mem_biUnion, Finset.mem_image] at hv
    obtain ⟨s, _, ν, _, rfl⟩ := hv
    exact ⟨ν, (vs s ν).property⟩
  have hS'_gen : LieSubmodule.lieSpan R 𝔤 (S' : Set M) = ⊤ := by
    rw [eq_top_iff, ← hS_gen]
    apply LieSubmodule.lieSpan_le.mpr
    intro s hs
    have hsum : s = ∑ ν ∈ Ss s, (vs s ν : M) := hvs s
    rw [hsum]
    apply sum_mem
    intro ν hν
    apply LieSubmodule.subset_lieSpan
    show (vs s ν : M) ∈ (S' : Set M)
    simp only [S', Finset.mem_coe, Finset.mem_biUnion, Finset.mem_image]
    exact ⟨s, hs, ν, hν, rfl⟩
  obtain ⟨T, hT⟩ := PBW.weightSpace_spanFinite S' hS'_gen hS'_wt hM.weight_bound μ
  exact Module.Finite.of_fg_top ⟨T, hT⟩

/--
[hilbert_noether_commRing](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/CategoryO.lean)
-/
theorem hilbert_noether_commRing
    {R : Type*} [CommRing R] [IsNoetherianRing R]
    {A : Type*} [CommRing A] [Algebra R A]
    {G : Type*} [Group G] [Fintype G]
    (algAct : G →* (A ≃ₐ[R] A))
    (hA_fg : Subalgebra.FG (⊤ : Subalgebra R A)) :
    (Subalgebra.invariants G algAct).FG := by
  letI : MulSemiringAction G A := MulSemiringAction.compHom A algAct
  letI : SMulCommClass G R A := ⟨fun g r a => by
    show (algAct g) (r • a) = r • (algAct g) a
    rw [Algebra.smul_def, map_mul, AlgEquiv.commutes, Algebra.smul_def]⟩
  haveI : Algebra.FiniteType R A := ⟨hA_fg⟩
  have hfg := hilbert_noether_fg (R := R) (A := A) (G := G)
  have hfg_sub : (FixedPoints.subalgebra R A G).FG :=
    (Subalgebra.fg_iff_finiteType _).mpr hfg
  have heq : FixedPoints.subalgebra R A G = Subalgebra.invariants G algAct := by
    ext a
    simp only [FixedPoints.subalgebra, Subalgebra.invariants, Subalgebra.mem_mk,
      Subsemiring.mem_mk, Submonoid.mem_mk]
    constructor
    · intro ha g; exact ha g
    · intro ha g; exact ha g
  rw [← heq]
  exact hfg_sub

/--
[symmetric_algebra_fg_top](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/CategoryO.lean)
-/
theorem symmetric_algebra_fg_top (R : Type*) [CommRing R]
    (L : Type*) [LieRing L] [LieAlgebra R L] [IsLieAbelian L]
    [Module.Free R L] [Module.Finite R L] :
    Subalgebra.FG (⊤ : Subalgebra R (SymmetricAlgebra R L)) := by
  by_cases hR : Nontrivial R
  · have hb := Module.Free.chooseBasis R L
    haveI : Finite (Module.Free.ChooseBasisIndex R L) := Module.Finite.finite_basis hb
    haveI : Algebra.FiniteType R (MvPolynomial (Module.Free.ChooseBasisIndex R L) R) :=
      Algebra.FiniteType.instMvPolynomialOfFinite
    haveI : Algebra.FiniteType R (SymmetricAlgebra R L) :=
      Algebra.FiniteType.equiv ‹Algebra.FiniteType R (MvPolynomial _ R)›
        (SymmetricAlgebra.equivMvPolynomial hb).symm
    exact Algebra.FiniteType.out
  · rw [not_nontrivial_iff_subsingleton] at hR
    haveI := hR
    refine ⟨∅, ?_⟩
    have : Subsingleton (SymmetricAlgebra R L) := by
      have h01 : (0 : R) = 1 := Subsingleton.elim _ _
      constructor; intro a b
      have : ∀ (x : SymmetricAlgebra R L), x = 0 := by
        intro x
        calc x = (1 : R) • x := by simp
          _ = (0 : R) • x := by rw [h01]
          _ = 0 := by simp
      rw [this a, this b]
    ext x
    simp [Subsingleton.elim x (algebraMap R _ 0)]

/--
[center_element_integral_on_catO](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/CategoryO.lean)
-/
theorem center_element_integral_on_catO
    {R : Type*} [CommRing R]
    {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra R 𝔤]
    {Δ : TriangularDecomposition R 𝔤}
    {rd : PositiveRootData Δ}
    {M : Type*} [AddCommGroup M] [Module R M]
    [LieRingModule 𝔤 M] [LieModule R 𝔤 M]
    (hM : IsCategoryO Δ rd M)
    (ueaAct : UniversalEnvelopingAlgebra R 𝔤 →ₐ[R] Module.End R M)
    (hcompat : ∀ (x : 𝔤) (m : M),
      ueaAct (UniversalEnvelopingAlgebra.ι R x) m = ⁅x, m⁆)
    (z : Subalgebra.center R (UniversalEnvelopingAlgebra R 𝔤)) :
    ∃ (p : Polynomial R), p.Monic ∧
      Polynomial.aeval (ueaAct (z : UniversalEnvelopingAlgebra R 𝔤)) p = 0 := by
  classical
  obtain ⟨S, hS_gen⟩ := hM.finitely_generated
  have hwd := hM.weight_decomp
  choose Ss vs hvs using (fun s => hwd s)
  let S' : Finset M := S.biUnion (fun s => (Ss s).image (fun ν => (vs s ν : M)))
  let Λ : Finset (Δ.𝔥 →ₗ[R] R) := S.biUnion (fun s => Ss s)
  have hS'_wt : ∀ v ∈ S', ∃ wt : Δ.𝔥 →ₗ[R] R, wt ∈ Λ ∧ v ∈ WeightSpace Δ M wt := by
    intro v hv
    simp only [S', Finset.mem_biUnion, Finset.mem_image] at hv
    obtain ⟨s, hs, ν, hν, rfl⟩ := hv
    exact ⟨ν, Finset.mem_biUnion.mpr ⟨s, hs, hν⟩, (vs s ν).property⟩
  have hS'_gen : LieSubmodule.lieSpan R 𝔤 (S' : Set M) = ⊤ := by
    rw [eq_top_iff, ← hS_gen]
    apply LieSubmodule.lieSpan_le.mpr
    intro s hs
    have hsum : s = ∑ ν ∈ Ss s, (vs s ν : M) := hvs s
    rw [hsum]
    apply sum_mem
    intro ν hν
    apply LieSubmodule.subset_lieSpan
    show (vs s ν : M) ∈ (S' : Set M)
    simp only [S', Finset.mem_coe, Finset.mem_biUnion, Finset.mem_image]
    exact ⟨s, hs, ν, hν, rfl⟩
  let E : Submodule R M := ⨆ μ ∈ Λ, WeightSpace Δ M μ
  have hμ_fin : ∀ μ ∈ Λ, Module.Finite R (WeightSpace Δ M μ) :=
    fun μ _ => CategoryO.weightSpace_finiteDimensional hM μ
  have hE_fin : E.FG := by
    apply Submodule.fg_biSup Λ
    intro μ hμ
    have : (⊤ : Submodule R ↥(WeightSpace Δ M μ)).FG := Module.finite_def.mp (hμ_fin μ hμ)
    rwa [Submodule.fg_top] at this
  have hS'_in_E : ∀ v ∈ S', v ∈ E := by
    intro v hv
    obtain ⟨wt, hwt_mem, hv_wt⟩ := hS'_wt v hv
    exact Submodule.mem_iSup_of_mem wt (Submodule.mem_iSup_of_mem hwt_mem hv_wt)
  have hz_preserves_wt : ∀ μ (m : M), m ∈ WeightSpace Δ M μ →
      ueaAct (z : UniversalEnvelopingAlgebra R 𝔤) m ∈ WeightSpace Δ M μ := by
    intro μ m hm h
    have hcomm : (z : UniversalEnvelopingAlgebra R 𝔤) *
        UniversalEnvelopingAlgebra.ι R (h : 𝔤) =
        UniversalEnvelopingAlgebra.ι R (h : 𝔤) * (z : UniversalEnvelopingAlgebra R 𝔤) := by
      have hz := z.property
      rw [Subalgebra.mem_center_iff] at hz
      exact (hz _).symm
    rw [← hcompat (h : 𝔤)]
    change (ueaAct (UniversalEnvelopingAlgebra.ι R ↑h) *
        ueaAct (↑z)) m = μ h • (ueaAct (↑z)) m
    rw [← map_mul, hcomm.symm, map_mul]
    change (ueaAct (↑z)) ((ueaAct (UniversalEnvelopingAlgebra.ι R ↑h)) m) = _
    rw [hcompat (h : 𝔤), hm h]
    exact (ueaAct (z : UniversalEnvelopingAlgebra R 𝔤)).map_smul (μ h) m
  have hz_preserves_E : ∀ m ∈ E, ueaAct (z : UniversalEnvelopingAlgebra R 𝔤) m ∈ E := by
    intro m hm
    rw [show E = ⨆ μ ∈ Λ, WeightSpace Δ M μ from rfl] at hm ⊢
    rw [Submodule.mem_iSup_finset_iff_exists_sum] at hm ⊢
    obtain ⟨f, hf⟩ := hm
    refine ⟨fun μ => ⟨ueaAct (↑z) (f μ), hz_preserves_wt μ _ (f μ).property⟩, ?_⟩
    rw [← hf]
    simp only [map_sum]
  haveI hE_mod_fin : Module.Finite R E := Module.Finite.of_fg hE_fin
  let zE : Module.End R E :=
    (ueaAct (z : UniversalEnvelopingAlgebra R 𝔤)).restrict hz_preserves_E
  obtain ⟨p, hp_monic, hp_aeval⟩ := LinearMap.exists_monic_and_aeval_eq_zero R zE
  have aeval_restrict_val : ∀ (q : Polynomial R) (e : M) (he : e ∈ E),
      (((Polynomial.aeval zE) q) ⟨e, he⟩ : M) =
      (Polynomial.aeval (ueaAct (↑z))) q e := by
    intro q
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ hq₁ hq₂ =>
      intro e he
      simp only [map_add, LinearMap.add_apply, Submodule.coe_add, hq₁ e he, hq₂ e he]
    | monomial n r =>
      intro e he
      simp only [Polynomial.aeval_monomial]
      change ↑((r • (ueaAct (↑z)).restrict hz_preserves_E ^ n) ⟨e, he⟩) =
             (r • ueaAct (↑z) ^ n) e
      simp only [LinearMap.smul_apply, Submodule.coe_smul]
      congr 1
      rw [Module.End.pow_restrict]; rfl
  have aeval_commutes : ∀ (q : Polynomial R) (x : 𝔤),
      Commute ((Polynomial.aeval (ueaAct (↑z))) q)
              (ueaAct (UniversalEnvelopingAlgebra.ι R x)) := by
    intro q x
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ hq₁ hq₂ => rw [map_add]; exact hq₁.add_left hq₂
    | monomial n r =>
      simp only [Polynomial.aeval_monomial]
      have hcomm_end : Commute (ueaAct (↑z)) (ueaAct (UniversalEnvelopingAlgebra.ι R x)) := by
        show ueaAct (↑z) * ueaAct (UniversalEnvelopingAlgebra.ι R x) =
             ueaAct (UniversalEnvelopingAlgebra.ι R x) * ueaAct (↑z)
        rw [← map_mul, ← map_mul]
        congr 1
        have hz := z.property
        rw [Subalgebra.mem_center_iff] at hz
        exact (hz _).symm
      exact (Algebra.commute_algebraMap_left r _).mul_left (hcomm_end.pow_left n)
  refine ⟨p, hp_monic, ?_⟩
  have hp_on_E : ∀ e ∈ E, (Polynomial.aeval (ueaAct (↑z))) p e = 0 := by
    intro e he
    have hzero : ((Polynomial.aeval zE) p) ⟨e, he⟩ = 0 := by
      rw [hp_aeval]; rfl
    rw [← aeval_restrict_val p e he]; exact congrArg Subtype.val hzero
  have hp_lie : ∀ (x : 𝔤) (m : M),
      (Polynomial.aeval (ueaAct (↑z))) p (⁅x, m⁆) =
      ⁅x, (Polynomial.aeval (ueaAct (↑z))) p m⁆ := by
    intro x m'
    rw [← hcompat x, ← hcompat x]
    have hcomm := aeval_commutes p x
    change ((Polynomial.aeval (ueaAct (↑z))) p)
        ((ueaAct (UniversalEnvelopingAlgebra.ι R x)) m') =
      (ueaAct (UniversalEnvelopingAlgebra.ι R x))
        (((Polynomial.aeval (ueaAct (↑z))) p) m')
    exact DFunLike.congr_fun hcomm.eq m'
  ext m
  simp only [LinearMap.zero_apply]
  let pz := (Polynomial.aeval (ueaAct (↑z))) p
  let kerPz : LieSubmodule R 𝔤 M :=
    { toSubmodule := LinearMap.ker pz
      lie_mem := by
        intro x m' hm'
        change m' ∈ LinearMap.ker pz at hm'
        change ⁅x, m'⁆ ∈ LinearMap.ker pz
        rw [LinearMap.mem_ker] at hm' ⊢
        rw [hp_lie x m', hm']
        exact lie_zero x }
  have hS'_in_ker : (S' : Set M) ⊆ (kerPz : Set M) := by
    intro v hv
    show v ∈ LinearMap.ker pz
    rw [LinearMap.mem_ker]
    exact hp_on_E v (hS'_in_E v hv)
  have hspan_le : LieSubmodule.lieSpan R 𝔤 (S' : Set M) ≤ kerPz :=
    LieSubmodule.lieSpan_le.mpr hS'_in_ker
  have hm_in_span : m ∈ LieSubmodule.lieSpan R 𝔤 (S' : Set M) := by
    rw [hS'_gen]; trivial
  have hm_in_ker := hspan_le hm_in_span
  show pz m = 0
  exact (LinearMap.mem_ker.mp hm_in_ker)

/--
[GeneralizedEigenspaceCenter.toLieSubmodule_coe](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/CategoryO.lean)
-/
lemma GeneralizedEigenspaceCenter.toLieSubmodule_coe
    {R : Type*} [CommRing R]
    {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra R 𝔤]
    (M : Type*) [AddCommGroup M] [Module R M]
    [LieRingModule 𝔤 M] [LieModule R 𝔤 M]
    (ueaAct : UniversalEnvelopingAlgebra R 𝔤 →ₐ[R] Module.End R M)
    (hcompat : ∀ (x : 𝔤) (m : M),
      ueaAct (UniversalEnvelopingAlgebra.ι R x) m = ⁅x, m⁆)
    (chi : ↥(Subalgebra.center R (UniversalEnvelopingAlgebra R 𝔤)) →ₐ[R] R) :
    (GeneralizedEigenspaceCenter.toLieSubmodule M ueaAct hcompat chi : Submodule R M) =
    GeneralizedEigenspaceCenter M ueaAct chi := by rfl

/--
[commute_pow_sub_smul_id](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/CategoryO.lean)
-/
lemma commute_pow_sub_smul_id {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (f g : Module.End R M) (hcomm : g * f = f * g)
    (c : R) (k : ℕ) (x : M) :
    ((f - c • (LinearMap.id : Module.End R M)) ^ k) (g x) =
    g (((f - c • (LinearMap.id : Module.End R M)) ^ k) x) := by
  have h1 : Commute g (f - c • (LinearMap.id : Module.End R M)) := by
    rw [Commute, SemiconjBy, mul_sub, sub_mul, hcomm]
    congr 1; ext y; simp
  exact congr_fun (congr_arg DFunLike.coe (h1.pow_right k).symm) x

/--
[idealChainFilt_antitone](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/CategoryO.lean)
-/
lemma idealChainFilt_antitone
    {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    {ι : Type*} (T : ι → Module.End R M) :
    ∀ n : ℕ, idealChainFilt T (n + 1) ≤ idealChainFilt T n := by
  intro n; induction n with
  | zero => exact le_top
  | succ n ih => exact iSup_mono (fun z => Submodule.map_mono ih)

/--
[mem_idealChainFilt_succ](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/CategoryO.lean)
-/
lemma mem_idealChainFilt_succ
    {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    {ι : Type*} (T : ι → Module.End R M) (n : ℕ) (z : ι) (m : M)
    (hm : m ∈ idealChainFilt T n) : T z m ∈ idealChainFilt T (n + 1) :=
  Submodule.mem_iSup_of_mem z (Submodule.mem_map.mpr ⟨m, hm, rfl⟩)

/--
[idealChainFilt_lie_stable](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/CategoryO.lean)
-/
lemma idealChainFilt_lie_stable
    {R : Type*} [CommRing R]
    {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra R 𝔤]
    {M : Type*} [AddCommGroup M] [Module R M]
    [LieRingModule 𝔤 M] [LieModule R 𝔤 M]
    {ι : Type*}
    (T : ι → Module.End R M)
    (hcomm : ∀ (x : 𝔤) (z : ι) (m : M), ⁅x, T z m⁆ = T z ⁅x, m⁆)
    (n : ℕ) : ∀ (x : 𝔤) (m : M),
    m ∈ idealChainFilt T n → ⁅x, m⁆ ∈ idealChainFilt T n := by
  induction n with
  | zero => intros; trivial
  | succ k ih =>
    intro xl m hm
    change m ∈ idealStepFilt T (idealChainFilt T k) at hm
    change ⁅xl, m⁆ ∈ idealStepFilt T (idealChainFilt T k)
    simp only [idealStepFilt] at hm ⊢
    apply Submodule.iSup_induction
      (motive := fun y => ⁅xl, y⁆ ∈ ⨆ z, Submodule.map (T z) (idealChainFilt T k))
      (fun z => Submodule.map (T z) (idealChainFilt T k)) hm
    · intro z y hy
      rw [Submodule.mem_map] at hy
      obtain ⟨m₀, hm₀, rfl⟩ := hy
      rw [hcomm]
      apply Submodule.mem_iSup_of_mem z
      exact Submodule.mem_map.mpr ⟨⁅xl, m₀⁆, ih xl m₀ hm₀, rfl⟩
    · simp [lie_zero]
    · intro y₁ y₂ hy₁ hy₂
      rw [lie_add]
      exact Submodule.add_mem _ hy₁ hy₂

/--
[CategoryO.detecting_submodule_gives_chain_bound](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/CategoryO.lean)
-/
theorem CategoryO.detecting_submodule_gives_chain_bound
    {R : Type*} [CommRing R]
    {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra R 𝔤]
    {M : Type*} [AddCommGroup M] [Module R M]
    [LieRingModule 𝔤 M] [LieModule R 𝔤 M]
    (E : Submodule R M)
    (hdetect : ∀ (N₁ N₂ : LieSubmodule R 𝔤 M), N₁ < N₂ →
      ∃ x, x ∈ (N₂ : Submodule R M) ⊓ E ∧ x ∉ (N₁ : Submodule R M))
    (n : ℕ)
    (hE_bound : ∀ (chain : Fin (n + 2) → Submodule R M),
      (∀ i, chain i ≤ E) → StrictMono chain → False) :
    ∀ (chain : Fin (n + 2) → LieSubmodule R 𝔤 M), StrictMono chain → False := by
  intro chain hchain
  let chain' : Fin (n + 2) → Submodule R M := fun i => (chain i : Submodule R M) ⊓ E
  have hchain' : StrictMono chain' := by
    intro i j hij
    have hlt := hchain hij
    obtain ⟨x, hx_mem, hx_not⟩ := hdetect (chain i) (chain j) hlt
    apply lt_of_le_of_ne
    · intro y hy
      exact ⟨(hchain.monotone hij.le) hy.1, hy.2⟩
    · intro heq
      have hxi : x ∈ chain' i := by rw [heq]; exact hx_mem
      exact hx_not (Submodule.mem_inf.mp hxi).1
  have hle : ∀ i, chain' i ≤ E := fun i => inf_le_right
  exact hE_bound chain' hle hchain'

/--
[section4_weightSpace_iSupIndep](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/CategoryO.lean)
-/
theorem section4_weightSpace_iSupIndep
    {R : Type*} [Field R]
    {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra R 𝔤]
    {Δ : TriangularDecomposition R 𝔤}
    {M : Type*} [AddCommGroup M] [Module R M]
    [LieRingModule 𝔤 M] [LieModule R 𝔤 M] :
    iSupIndep fun μ : Δ.𝔥 →ₗ[R] R => (WeightSpace Δ M μ : Submodule R M) := by
  haveI : IsLieAbelian Δ.𝔥 := Δ.h_abelian
  simp_rw [fun μ => weightSpace_eq_mathlib_weightSpace (Δ := Δ) (M := M) μ]
  exact ((LieSubmodule.iSupIndep_toSubmodule.mpr
    (LieModule.iSupIndep_genWeightSpace R Δ.𝔥 M)).comp
    DFunLike.coe_injective).mono
    fun χ => LieModule.weightSpace_le_genWeightSpace M (χ ·)

/--
[weightSpace_iSupIndep](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/CategoryO.lean)
-/
theorem weightSpace_iSupIndep
    {R : Type*} [Field R]
    {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra R 𝔤]
    {Δ : TriangularDecomposition R 𝔤}
    {M : Type*} [AddCommGroup M] [Module R M]
    [LieRingModule 𝔤 M] [LieModule R 𝔤 M] :
    iSupIndep fun μ : Δ.𝔥 →ₗ[R] R => (WeightSpace Δ M μ : Submodule R M) :=
  section4_weightSpace_iSupIndep

/--
[weightSpace_sum_eq_zero_components](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/CategoryO.lean)
-/
theorem weightSpace_sum_eq_zero_components
    {R : Type*} [Field R]
    {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra R 𝔤]
    {Δ : TriangularDecomposition R 𝔤}
    {M : Type*} [AddCommGroup M] [Module R M]
    [LieRingModule 𝔤 M] [LieModule R 𝔤 M]
    (S : Finset (Δ.𝔥 →ₗ[R] R))
    (v : (μ : Δ.𝔥 →ₗ[R] R) → WeightSpace Δ M μ)
    (hsum : ∑ μ ∈ S, (v μ : M) = 0)
    (μ : Δ.𝔥 →ₗ[R] R) (hμ : μ ∈ S) :
    (v μ : M) = 0 := by
  have hindep := @weightSpace_iSupIndep R _ 𝔤 _ _ Δ M _ _ _ _
  rw [iSupIndep_iff_finset_sum_eq_zero_imp_eq_zero] at hindep
  exact hindep S (fun σ => (v σ : M)) (fun σ _ => (v σ).property) hsum μ hμ

/--
[lieSubmodule_weight_decomp](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/CategoryO.lean)
-/
theorem lieSubmodule_weight_decomp
    {R : Type*} [Field R]
    {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra R 𝔤]
    {Δ : TriangularDecomposition R 𝔤}
    {M : Type*} [AddCommGroup M] [Module R M]
    [LieRingModule 𝔤 M] [LieModule R 𝔤 M]
    (hwd : HasWeightDecomposition Δ M)
    (N : LieSubmodule R 𝔤 M)
    (m : M) (hm : m ∈ N) :
    ∃ (T : Finset (Δ.𝔥 →ₗ[R] R)) (w : (μ : Δ.𝔥 →ₗ[R] R) → WeightSpace Δ M μ),
      m = ∑ μ ∈ T, (w μ : M) ∧ ∀ μ ∈ T, (w μ : M) ∈ N := by
  obtain ⟨S, v, hdecomp⟩ := hwd m
  refine ⟨S, v, hdecomp, fun ν hν => ?_⟩
  have mk_weight : ∀ σ : Δ.𝔥 →ₗ[R] R,
      (LieSubmodule.Quotient.mk' N (v σ : M)) ∈ WeightSpace Δ (M ⧸ N) σ := by
    intro σ h
    rw [show ⁅(h : 𝔤), LieSubmodule.Quotient.mk' N (v σ : M)⁆ =
        LieSubmodule.Quotient.mk' N ⁅(h : 𝔤), (v σ : M)⁆ from rfl]
    rw [(v σ).property h]
    exact map_smul (LieSubmodule.Quotient.mk' N).toLinearMap (σ h) (v σ : M)
  let qv : (σ : Δ.𝔥 →ₗ[R] R) → WeightSpace Δ (M ⧸ N) σ :=
    fun σ => ⟨LieSubmodule.Quotient.mk' N (v σ : M), mk_weight σ⟩
  have hsum : ∑ σ ∈ S, (qv σ : M ⧸ N) = 0 := by
    simp only [qv]
    rw [show ∑ σ ∈ S, (LieSubmodule.Quotient.mk' N (v σ : M) : M ⧸ N) =
        LieSubmodule.Quotient.mk' N (∑ σ ∈ S, (v σ : M)) from
      (map_sum (LieSubmodule.Quotient.mk' N).toLinearMap (fun σ => (v σ : M)) S).symm]
    rw [← hdecomp]
    exact (LieSubmodule.Quotient.mk_eq_zero (N := N)).mpr hm
  have hν_zero := weightSpace_sum_eq_zero_components S qv hsum ν hν
  simp only [qv] at hν_zero
  rwa [LieSubmodule.Quotient.mk_eq_zero (N := N)] at hν_zero

/--
[weightDecomp_component_mem_lieSubmodule](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/CategoryO.lean)
-/
theorem weightDecomp_component_mem_lieSubmodule
    {R : Type*} [Field R]
    {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra R 𝔤]
    {Δ : TriangularDecomposition R 𝔤}
    {M : Type*} [AddCommGroup M] [Module R M]
    [LieRingModule 𝔤 M] [LieModule R 𝔤 M]
    (hwd : HasWeightDecomposition Δ M)
    (N : LieSubmodule R 𝔤 M)
    (m : M) (hm : m ∈ N)
    (S : Finset (Δ.𝔥 →ₗ[R] R))
    (v : (μ : Δ.𝔥 →ₗ[R] R) → WeightSpace Δ M μ)
    (hdecomp : m = ∑ μ ∈ S, (v μ : M))
    (μ : Δ.𝔥 →ₗ[R] R) (hμ : μ ∈ S) :
    (v μ : M) ∈ N := by
  classical
  obtain ⟨T, w, hdecomp_w, hw_mem⟩ := lieSubmodule_weight_decomp hwd N m hm
  let d : (ν : Δ.𝔥 →ₗ[R] R) → WeightSpace Δ M ν := fun ν =>
    ⟨(if ν ∈ S then (v ν : M) else 0) - (if ν ∈ T then (w ν : M) else 0),
     (WeightSpace Δ M ν).sub_mem
       (by split_ifs with h; exact (v ν).property; exact (WeightSpace Δ M ν).zero_mem)
       (by split_ifs with h; exact (w ν).property; exact (WeightSpace Δ M ν).zero_mem)⟩
  have hdsum : ∑ ν ∈ S ∪ T, (d ν : M) = 0 := by
    simp only [d, sub_eq_add_neg]
    rw [Finset.sum_add_distrib]
    have hv_sum : ∑ ν ∈ S ∪ T, (if ν ∈ S then (v ν : M) else 0) = ∑ ν ∈ S, (v ν : M) := by
      rw [← Finset.sum_filter]
      congr 1; ext ν; simp [Finset.mem_filter, Finset.mem_union]
    have hw_sum : ∑ ν ∈ S ∪ T, (-(if ν ∈ T then (w ν : M) else 0)) = -(∑ ν ∈ T, (w ν : M)) := by
      conv_lhs => arg 2; ext ν; rw [apply_ite Neg.neg, neg_zero]
      rw [← Finset.sum_filter]
      have hfilt : Finset.filter (fun a => a ∈ T) (S ∪ T) = T := by
        ext ν; simp [Finset.mem_filter, Finset.mem_union]
      rw [hfilt, Finset.sum_neg_distrib]
    rw [hv_sum, hw_sum, ← hdecomp, ← hdecomp_w, add_neg_cancel]
  have hd_zero := weightSpace_sum_eq_zero_components (S ∪ T) d hdsum μ
    (Finset.mem_union_left T hμ)
  simp only [d] at hd_zero
  rw [if_pos hμ] at hd_zero
  rw [sub_eq_zero] at hd_zero
  rw [hd_zero]
  split_ifs with h
  · exact hw_mem μ h
  · exact N.zero_mem

/--
[IsCategoryO_quotient](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/CategoryO.lean)
-/
theorem IsCategoryO_quotient
    {R : Type*} [Field R]
    {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra R 𝔤]
    {Δ : TriangularDecomposition R 𝔤}
    {rd : PositiveRootData Δ}
    {X : Type*} [AddCommGroup X] [Module R X]
    [LieRingModule 𝔤 X] [LieModule R 𝔤 X]
    (hXO : IsCategoryO Δ rd X)
    (Z : LieSubmodule R 𝔤 X) :
    IsCategoryO Δ rd (X ⧸ Z) where
  finitely_generated := by
    classical
    obtain ⟨S, hS⟩ := hXO.finitely_generated
    refine ⟨S.image (LieSubmodule.Quotient.mk' Z), ?_⟩
    rw [eq_top_iff]
    intro q _
    obtain ⟨x, rfl⟩ := LieSubmodule.Quotient.surjective_mk' Z q
    have hx : x ∈ (LieSubmodule.lieSpan R 𝔤 (S : Set X) : LieSubmodule R 𝔤 X) := by
      rw [hS]; trivial
    suffices LieSubmodule.map (LieSubmodule.Quotient.mk' Z)
        (LieSubmodule.lieSpan R 𝔤 (S : Set X)) ≤
        LieSubmodule.lieSpan R 𝔤
          (↑(S.image (LieSubmodule.Quotient.mk' Z)) : Set (X ⧸ Z)) by
      exact this ⟨x, hx, rfl⟩
    rw [LieSubmodule.map_le_iff_le_comap, LieSubmodule.lieSpan_le]
    intro s hs
    apply LieSubmodule.mem_comap.mpr
    apply LieSubmodule.subset_lieSpan
    simp only [Finset.coe_image]
    exact Set.mem_image_of_mem _ hs
  weight_decomp := by
    intro m_bar
    obtain ⟨m, rfl⟩ := LieSubmodule.Quotient.surjective_mk' Z m_bar
    obtain ⟨S, v, hm⟩ := hXO.weight_decomp m
    refine ⟨S, fun μ => ⟨(LieSubmodule.Quotient.mk' Z) (v μ : X), fun h => ?_⟩, ?_⟩
    · rw [← LieModuleHom.map_lie]
      rw [(v μ).prop h]
      exact map_smul (LieSubmodule.Quotient.mk' Z).toLinearMap (μ h) (v μ : X)
    · conv_lhs => rw [hm]
      rw [map_sum]
  weight_bound := by
    obtain ⟨bds, hbds⟩ := hXO.weight_bound
    refine ⟨bds, fun μ hμ => hbds μ ?_⟩
    rw [weights, Set.mem_setOf_eq] at hμ ⊢
    intro hbot
    apply hμ; clear hμ
    rw [eq_bot_iff]
    intro q hq
    obtain ⟨m, rfl⟩ := LieSubmodule.Quotient.surjective_mk' Z q
    obtain ⟨S, v, hm⟩ := hXO.weight_decomp m
    have mk_wt : ∀ ν, (LieSubmodule.Quotient.mk' Z (v ν : X)) ∈
        WeightSpace Δ (X ⧸ Z) ν := by
      intro ν h
      rw [← LieModuleHom.map_lie, (v ν).prop h]
      exact map_smul (LieSubmodule.Quotient.mk' Z).toLinearMap (ν h) (v ν : X)
    classical
    let S' := {μ} ∪ S
    let w : (ν : Δ.𝔥 →ₗ[R] R) → WeightSpace Δ (X ⧸ Z) ν := fun ν =>
      ⟨(if ν ∈ S then (LieSubmodule.Quotient.mk' Z (v ν : X)) else 0) -
       (if ν = μ then LieSubmodule.Quotient.mk' Z m else 0),
       (WeightSpace Δ (X ⧸ Z) ν).sub_mem
         (by split_ifs with h
             · exact mk_wt ν
             · exact (WeightSpace Δ (X ⧸ Z) ν).zero_mem)
         (by split_ifs with h
             · exact h ▸ hq
             · exact (WeightSpace Δ (X ⧸ Z) ν).zero_mem)⟩
    have hsum : ∑ ν ∈ S', (w ν : X ⧸ Z) = 0 := by
      simp only [w, S']
      rw [Finset.sum_sub_distrib]
      rw [sub_eq_zero]
      have hlhs : (∑ x ∈ {μ} ∪ S, (if x ∈ S then
            (LieSubmodule.Quotient.mk' Z) ↑(v x) else 0)) =
          ∑ x ∈ S, (LieSubmodule.Quotient.mk' Z) ↑(v x) := by
        rw [← Finset.sum_filter]
        congr 1
        ext x
        simp [Finset.mem_filter]
      have hrhs : (∑ x ∈ {μ} ∪ S, (if x = μ then
            (LieSubmodule.Quotient.mk' Z) m else 0)) =
          (LieSubmodule.Quotient.mk' Z) m := by
        rw [Finset.sum_ite_eq']
        simp
      rw [hlhs, hrhs]
      conv_rhs => rw [hm]
      rw [map_sum]
    have hwμ := weightSpace_sum_eq_zero_components S' w hsum μ
      (Finset.mem_union_left S (Finset.mem_singleton_self μ))
    simp only [w] at hwμ
    simp only [if_true] at hwμ
    rw [sub_eq_zero] at hwμ
    split_ifs at hwμ with h
    ·
      have hv_zero : (v μ : X) = 0 := by
        rw [eq_bot_iff] at hbot
        exact hbot (v μ).property
      rw [hv_zero, map_zero] at hwμ
      exact hwμ.symm
    ·
      exact hwμ.symm

/--
[CategoryO.subquotient_has_weight_vector](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/CategoryO.lean)
-/
lemma CategoryO.subquotient_has_weight_vector
    {R : Type*} [Field R]
    {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra R 𝔤]
    {Δ : TriangularDecomposition R 𝔤}
    {rd : PositiveRootData Δ}
    {M : Type*} [AddCommGroup M] [Module R M]
    [LieRingModule 𝔤 M] [LieModule R 𝔤 M]
    (hM : IsCategoryO Δ rd M)
    (N₁ N₂ : LieSubmodule R 𝔤 M) (hlt : N₁ < N₂) :
    ∃ γ, ∃ x, x ∈ (N₂ : Submodule R M) ⊓ WeightSpace Δ M γ ∧
      x ∉ (N₁ : Submodule R M) := by
  obtain ⟨x, hx_N2, hx_N1⟩ := SetLike.exists_of_lt hlt
  obtain ⟨S, v, hdecomp⟩ := hM.weight_decomp x
  by_contra h_all
  push Not at h_all
  apply hx_N1
  rw [hdecomp]
  apply (N₁ : Submodule R M).sum_mem
  intro μ hμS
  have hv_N2 : (v μ : M) ∈ N₂ :=
    weightDecomp_component_mem_lieSubmodule hM.weight_decomp N₂ x hx_N2 S v hdecomp μ hμS
  have hv_wt : (v μ : M) ∈ WeightSpace Δ M μ := (v μ).property
  exact h_all μ (v μ : M) ⟨hv_N2, hv_wt⟩

/--
[PositiveRootData.qPlus_cone_inter_finite](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/CategoryO.lean)
-/
theorem TriangularDecomposition.PositiveRootData.qPlus_cone_inter_finite
    {R : Type*} [CommRing R]
    {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra R 𝔤]
    {Δ : TriangularDecomposition R 𝔤}
    (rd : PositiveRootData Δ)
    (a b : Δ.𝔥 →ₗ[R] R) :
    ∃ (T : Finset (Δ.𝔥 →ₗ[R] R)),
      ∀ γ, rd.IsInQPlus (a - γ) → rd.IsInQPlus (b - γ) → γ ∈ T :=
  rd.cone_inter_finite a b

/--
[casimir_coset_weight_finite](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/CategoryO.lean)
-/
theorem casimir_coset_weight_finite
    {R : Type*} [CommRing R]
    {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra R 𝔤]
    (Δ : TriangularDecomposition R 𝔤)
    (rd : PositiveRootData Δ)
    (M : Type*) [AddCommGroup M] [Module R M]
    [LieRingModule 𝔤 M] [LieModule R 𝔤 M]
    (hM : IsCategoryO Δ rd M)
    (wt : Δ.𝔥 →ₗ[R] R) :
    ∃ (T : Finset (Δ.𝔥 →ₗ[R] R)),
      ∀ γ, γ ∈ weights Δ M → rd.IsInQPlus (wt - γ) → γ ∈ T := by
  classical
  obtain ⟨bds, hbds⟩ := hM.weight_bound
  let Tw : (Δ.𝔥 →ₗ[R] R) → Finset (Δ.𝔥 →ₗ[R] R) :=
    fun w => (rd.qPlus_cone_inter_finite w wt).choose
  have hTw : ∀ w γ, rd.IsInQPlus (w - γ) → rd.IsInQPlus (wt - γ) → γ ∈ Tw w :=
    fun w => (rd.qPlus_cone_inter_finite w wt).choose_spec
  refine ⟨bds.biUnion Tw, fun γ hγ_wt hγ_qplus => ?_⟩
  obtain ⟨w, hw_mem, hw_qplus⟩ := hbds γ hγ_wt
  exact Finset.mem_biUnion.mpr ⟨w, hw_mem, hTw w γ hw_qplus hγ_qplus⟩

/--
[CategoryO.casimir_weight_finiteness](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/CategoryO.lean)
-/
lemma CategoryO.casimir_weight_finiteness
    {R : Type*} [CommRing R]
    {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra R 𝔤]
    {Δ : TriangularDecomposition R 𝔤}
    {rd : PositiveRootData Δ}
    {M : Type*} [AddCommGroup M] [Module R M]
    [LieRingModule 𝔤 M] [LieModule R 𝔤 M]
    (hM : IsCategoryO Δ rd M) :
    ∃ (S : Finset (Δ.𝔥 →ₗ[R] R)),
      ∀ γ, (∃ (N₁ N₂ : LieSubmodule R 𝔤 M), N₁ < N₂ ∧
        ∃ x, x ∈ (N₂ : Submodule R M) ⊓ WeightSpace Δ M γ ∧
          x ∉ (N₁ : Submodule R M)) → γ ∈ S := by
  classical
  obtain ⟨bds, hbds⟩ := hM.weight_bound
  choose Twt hTwt using fun wt => casimir_coset_weight_finite Δ rd M hM wt
  refine ⟨bds.biUnion Twt, fun γ hγ => ?_⟩
  obtain ⟨N₁, N₂, hlt, x, hx_mem, hx_not⟩ := hγ
  have hx_wt : x ∈ (WeightSpace Δ M γ : Submodule R M) :=
    (Submodule.mem_inf.mp hx_mem).2
  have hx_ne : x ≠ 0 := by
    intro h; apply hx_not; rw [h]; exact (N₁ : Submodule R M).zero_mem
  have hγ_wt : γ ∈ weights Δ M := by
    show WeightSpace Δ M γ ≠ ⊥
    intro h
    have : x ∈ (⊥ : Submodule R M) := h ▸ hx_wt
    simp at this
    exact hx_ne this
  obtain ⟨wt, hwt_mem, hwt_qplus⟩ := hbds γ hγ_wt
  have hγ_in_Twt : γ ∈ Twt wt := (hTwt wt) γ hγ_wt hwt_qplus
  exact Finset.mem_biUnion.mpr ⟨wt, hwt_mem, hγ_in_Twt⟩

/--
[CategoryO.casimir_singular_weight_detection](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/CategoryO.lean)
-/
theorem CategoryO.casimir_singular_weight_detection
    {R : Type*} [Field R]
    {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra R 𝔤]
    {Δ : TriangularDecomposition R 𝔤}
    {rd : PositiveRootData Δ}
    {M : Type*} [AddCommGroup M] [Module R M]
    [LieRingModule 𝔤 M] [LieModule R 𝔤 M]
    (hM : IsCategoryO Δ rd M) :
    ∃ (S : Finset (Δ.𝔥 →ₗ[R] R)),
      ∀ (N₁ N₂ : LieSubmodule R 𝔤 M), N₁ < N₂ →
        ∃ γ ∈ S, ∃ x, x ∈ (N₂ : Submodule R M) ⊓ WeightSpace Δ M γ ∧
          x ∉ (N₁ : Submodule R M) := by
  obtain ⟨S, hS_finite⟩ := CategoryO.casimir_weight_finiteness hM
  exact ⟨S, fun N₁ N₂ hlt => by
    obtain ⟨γ, x, hx_mem, hx_not⟩ := CategoryO.subquotient_has_weight_vector hM N₁ N₂ hlt
    exact ⟨γ, hS_finite γ ⟨N₁, N₂, hlt, x, hx_mem, hx_not⟩, x, hx_mem, hx_not⟩⟩

/--
[strictMono_fin_le_val](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/CategoryO.lean)
-/
lemma strictMono_fin_le_val {n : ℕ} {f : Fin n → ℕ} (hf : StrictMono f) :
    ∀ i : Fin n, i.val ≤ f i := by
  intro ⟨i, hi⟩
  induction i with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    have hj : j < n := by omega
    have h1 : f ⟨j, hj⟩ < f ⟨j + 1, hi⟩ := hf (Fin.mk_lt_mk.mpr (by omega))
    have h2 : j ≤ f ⟨j, hj⟩ := ih hj
    show j + 1 ≤ f ⟨j + 1, hi⟩; omega

/--
[findim_submodule_chain_bound](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/CategoryO.lean)
-/
theorem findim_submodule_chain_bound
    {K : Type*} [DivisionRing K]
    {V : Type*} [AddCommGroup V] [Module K V]
    (E : Submodule K V) [FiniteDimensional K E] :
    ∀ (chain : Fin (Module.finrank K E + 2) → Submodule K V),
      (∀ i, chain i ≤ E) → StrictMono chain → False := by
  intro chain hle hmon
  have hfd : ∀ i, FiniteDimensional K ↥(chain i) :=
    fun i => Submodule.finiteDimensional_of_le (hle i)
  have hbound : ∀ i, Module.finrank K ↥(chain i) ≤ Module.finrank K E :=
    fun i => Submodule.finrank_mono (hle i)
  have hfm : StrictMono (fun i => Module.finrank K ↥(chain i)) := by
    intro a b hab; exact Submodule.finrank_lt_finrank_of_lt (hmon hab)
  have hge := strictMono_fin_le_val hfm ⟨Module.finrank K E + 1, by omega⟩
  have hle' := hbound ⟨Module.finrank K E + 1, by omega⟩
  simp at hge; omega

/--
[CategoryO.weightSpaceSum_chain_bound](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/CategoryO.lean)
-/
theorem CategoryO.weightSpaceSum_chain_bound
    {R : Type*} [Field R]
    {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra R 𝔤]
    {Δ : TriangularDecomposition R 𝔤}
    {rd : PositiveRootData Δ}
    {M : Type*} [AddCommGroup M] [Module R M]
    [LieRingModule 𝔤 M] [LieModule R 𝔤 M]
    (hM : IsCategoryO Δ rd M)
    (S : Finset (Δ.𝔥 →ₗ[R] R)) :
    ∃ (n : ℕ), ∀ (chain : Fin (n + 2) → Submodule R M),
      (∀ i, chain i ≤ ⨆ μ ∈ S, WeightSpace Δ M μ) → StrictMono chain → False := by
  have hE_fd : FiniteDimensional R ↥(⨆ μ ∈ S, WeightSpace Δ M μ) := by
    have hfg : (⨆ μ ∈ S, WeightSpace Δ M μ).FG := by
      apply Submodule.fg_biSup S
      intro μ _
      have hfin := CategoryO.weightSpace_finiteDimensional hM μ
      have htop : (⊤ : Submodule R (WeightSpace Δ M μ)).FG := Module.finite_def.mp hfin
      rwa [Submodule.fg_top] at htop
    change Module.Finite R ↥(⨆ μ ∈ S, WeightSpace Δ M μ)
    rw [Module.finite_def, Submodule.fg_top]; exact hfg
  exact ⟨Module.finrank R ↥(⨆ μ ∈ S, WeightSpace Δ M μ),
         findim_submodule_chain_bound _⟩

/--
[CategoryO.casimir_detecting_submodule](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/CategoryO.lean)
-/
theorem CategoryO.casimir_detecting_submodule
    {R : Type*} [Field R]
    {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra R 𝔤]
    {Δ : TriangularDecomposition R 𝔤}
    {rd : PositiveRootData Δ}
    {M : Type*} [AddCommGroup M] [Module R M]
    [LieRingModule 𝔤 M] [LieModule R 𝔤 M]
    (hM : IsCategoryO Δ rd M) :
    ∃ (E : Submodule R M) (n : ℕ),
      (∀ (N₁ N₂ : LieSubmodule R 𝔤 M), N₁ < N₂ →
        ∃ x, x ∈ (N₂ : Submodule R M) ⊓ E ∧ x ∉ (N₁ : Submodule R M)) ∧
      (∀ (chain : Fin (n + 2) → Submodule R M),
        (∀ i, chain i ≤ E) → StrictMono chain → False) := by
  obtain ⟨S, hS_detect⟩ := CategoryO.casimir_singular_weight_detection hM
  obtain ⟨n, hE_bound⟩ := CategoryO.weightSpaceSum_chain_bound hM S
  refine ⟨⨆ μ ∈ S, WeightSpace Δ M μ, n, ?_, ?_⟩
  · intro N₁ N₂ hlt
    obtain ⟨γ, hγS, x, hx_mem, hx_not⟩ := hS_detect N₁ N₂ hlt
    exact ⟨x, Submodule.mem_inf.mpr ⟨(Submodule.mem_inf.mp hx_mem).1,
      Submodule.mem_iSup_of_mem γ (Submodule.mem_iSup_of_mem hγS
        (Submodule.mem_inf.mp hx_mem).2)⟩, hx_not⟩
  · exact hE_bound

/--
[CategoryO.finite_length](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/CategoryO.lean)
-/
theorem CategoryO.finite_length
    {R : Type*} [Field R]
    {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra R 𝔤]
    {Δ : TriangularDecomposition R 𝔤}
    {rd : PositiveRootData Δ}
    {M : Type*} [AddCommGroup M] [Module R M]
    [LieRingModule 𝔤 M] [LieModule R 𝔤 M]
    (hM : IsCategoryO Δ rd M) :
    ∃ (n : ℕ), ∀ (chain : Fin (n + 2) → LieSubmodule R 𝔤 M),
      StrictMono chain → False := by
  obtain ⟨E, n, hdetect, hE_bound⟩ := CategoryO.casimir_detecting_submodule hM
  exact ⟨n, CategoryO.detecting_submodule_gives_chain_bound E hdetect n hE_bound⟩

/--
[CategoryO.wellFoundedGT](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/CategoryO.lean)
-/
theorem CategoryO.wellFoundedGT
    {R : Type*} [Field R]
    {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra R 𝔤]
    {Δ : TriangularDecomposition R 𝔤}
    {rd : PositiveRootData Δ}
    {M : Type*} [AddCommGroup M] [Module R M]
    [LieRingModule 𝔤 M] [LieModule R 𝔤 M]
    (hM : IsCategoryO Δ rd M) :
    WellFoundedGT (LieSubmodule R 𝔤 M) := by
  obtain ⟨n, hn⟩ := CategoryO.finite_length hM
  rw [WellFoundedGT, RelEmbedding.wellFounded_iff_isEmpty]
  refine ⟨fun f => ?_⟩
  apply hn (fun (i : Fin (n + 2)) => f i)
  intro i j hij
  exact f.map_rel_iff.2 hij

end CategoryOResults

/--
[lie_hom_commutes_uea_act](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/CategoryO.lean)
-/
lemma lie_hom_commutes_uea_act
    {R : Type*} [CommRing R]
    {L : Type*} [LieRing L] [LieAlgebra R L]
    {M : Type*} [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
    {N : Type*} [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]
    (f : M →ₗ⁅R, L⁆ N) (u : UniversalEnvelopingAlgebra R L) (m : M) :
    f (((UniversalEnvelopingAlgebra.lift R (LieModule.toEnd R L M)) u) m) =
    ((UniversalEnvelopingAlgebra.lift R (LieModule.toEnd R L N)) u) (f m) := by
  obtain ⟨t, rfl⟩ := RingCon.mkₐ_surjective (α := R) (UniversalEnvelopingAlgebra.ringCon R L) u
  suffices h : ∀ m' : M,
      f (((UniversalEnvelopingAlgebra.lift R (LieModule.toEnd R L M))
           ((UniversalEnvelopingAlgebra.mkAlgHom R L) t)) m') =
      ((UniversalEnvelopingAlgebra.lift R (LieModule.toEnd R L N))
        ((UniversalEnvelopingAlgebra.mkAlgHom R L) t)) (f m') from h m
  induction t using TensorAlgebra.induction with
  | algebraMap r =>
    intro m'
    simp only [Algebra.algebraMap_eq_smul_one]
    simp
  | ι x =>
    intro m'
    rw [show (UniversalEnvelopingAlgebra.mkAlgHom R L) ((TensorAlgebra.ι R) x) =
            (UniversalEnvelopingAlgebra.ι R) x from rfl]
    rw [UniversalEnvelopingAlgebra.lift_ι_apply, UniversalEnvelopingAlgebra.lift_ι_apply]
    simp only [LieModule.toEnd_apply_apply]
    exact f.map_lie x m'
  | mul a b ha hb =>
    intro m'
    rw [map_mul, map_mul, map_mul]
    show f (((UniversalEnvelopingAlgebra.lift R (LieModule.toEnd R L M))
             ((UniversalEnvelopingAlgebra.mkAlgHom R L) a))
            (((UniversalEnvelopingAlgebra.lift R (LieModule.toEnd R L M))
               ((UniversalEnvelopingAlgebra.mkAlgHom R L) b)) m')) =
         ((UniversalEnvelopingAlgebra.lift R (LieModule.toEnd R L N))
           ((UniversalEnvelopingAlgebra.mkAlgHom R L) a))
          (((UniversalEnvelopingAlgebra.lift R (LieModule.toEnd R L N))
             ((UniversalEnvelopingAlgebra.mkAlgHom R L) b)) (f m'))
    rw [ha]
    congr 1
    exact hb m'
  | add a b ha hb =>
    intro m'
    rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add]
    congr 1
    · exact ha m'
    · exact hb m'

/--
[verma_singular_one_dim](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/CategoryO.lean)
-/
theorem verma_singular_one_dim
    {R : Type*} [CommRing R]
    {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra R 𝔤]
    {Δ : TriangularDecomposition R 𝔤}
    {M : Type*} [AddCommGroup M] [Module R M]
    [LieRingModule 𝔤 M] [LieModule R 𝔤 M]
    (wt : Δ.𝔥 →ₗ[R] R)
    (hM : IsVermaModule Δ M wt)
    (μ : Δ.𝔥 →ₗ[R] R)
    (v₁ v₂ : M)
    (hv₁_ne : v₁ ≠ 0)
    (hv₁_wt : ∀ (h : Δ.𝔥), ⁅(h : 𝔤), v₁⁆ = μ h • v₁)
    (hv₁_npos : ∀ (e : Δ.𝔫_pos), ⁅(e : 𝔤), v₁⁆ = 0)
    (hv₂_wt : ∀ (h : Δ.𝔥), ⁅(h : 𝔤), v₂⁆ = μ h • v₂)
    (hv₂_npos : ∀ (e : Δ.𝔫_pos), ⁅(e : 𝔤), v₂⁆ = 0) :
    ∃ (c : R), v₂ = c • v₁ := by
  letI : Module (UniversalEnvelopingAlgebra R Δ.𝔫_neg) M := instModuleUEASubalg Δ.𝔫_neg M
  obtain ⟨u₁, hu₁⟩ := pbw_verma_surjective hM v₁
  obtain ⟨u₂, hu₂⟩ := pbw_verma_surjective hM v₂
  subst v₁
  subst v₂
  exact pbw_nminus_singular_proportional hM μ u₁ u₂ hv₁_ne hv₁_wt hv₁_npos hv₂_wt hv₂_npos

/--
[verma_hom_unique_up_to_scalar](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/CategoryO.lean)
-/
theorem verma_hom_unique_up_to_scalar
    {R : Type*} [CommRing R]
    {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra R 𝔤]
    {Δ : TriangularDecomposition R 𝔤}
    {Mmu : Type*} [AddCommGroup Mmu] [Module R Mmu]
    [LieRingModule 𝔤 Mmu] [LieModule R 𝔤 Mmu]
    {Mlam : Type*} [AddCommGroup Mlam] [Module R Mlam]
    [LieRingModule 𝔤 Mlam] [LieModule R 𝔤 Mlam]
    (wt_mu wt_lam : Δ.𝔥 →ₗ[R] R)
    (hMmu : IsVermaModule Δ Mmu wt_mu)
    (hMlam : IsVermaModule Δ Mlam wt_lam)
    (eta eta' : Mmu →ₗ⁅R, 𝔤⁆ Mlam)
    (heta_ne : eta ≠ 0) :
    ∃ (c : R), ∀ m, eta' m = c • eta m := by
  have heta_vmu_ne : eta hMmu.highestWeightVec ≠ 0 := by
    intro h
    apply heta_ne
    have hker : hMmu.highestWeightVec ∈ LieModuleHom.ker eta :=
      LieModuleHom.mem_ker.mpr h
    have hspan_le : LieSubmodule.lieSpan R 𝔤 {hMmu.highestWeightVec} ≤
        LieModuleHom.ker eta :=
      LieSubmodule.lieSpan_le.mpr (Set.singleton_subset_iff.mpr hker)
    have hker_top : LieModuleHom.ker eta = ⊤ :=
      eq_top_iff.mpr (hMmu.generates ▸ hspan_le)
    ext m
    have hm : m ∈ LieModuleHom.ker eta := hker_top ▸ LieSubmodule.mem_top m
    simp [LieModuleHom.mem_ker.mp hm]
  obtain ⟨c, hc⟩ := verma_singular_one_dim wt_lam hMlam wt_mu
    (eta hMmu.highestWeightVec) (eta' hMmu.highestWeightVec)
    heta_vmu_ne
    (fun h => by rw [← LieModuleHom.map_lie]; rw [hMmu.cartan_action]; simp [map_smul])
    (fun e => by rw [← LieModuleHom.map_lie]; rw [hMmu.npos_action]; simp)
    (fun h => by rw [← LieModuleHom.map_lie]; rw [hMmu.cartan_action]; simp [map_smul])
    (fun e => by rw [← LieModuleHom.map_lie]; rw [hMmu.npos_action]; simp)
  have hval : (eta' - c • eta) hMmu.highestWeightVec = 0 := by
    simp [LieModuleHom.sub_apply, LieModuleHom.smul_apply, hc, sub_self]
  have hker_top : LieModuleHom.ker (eta' - c • eta) = ⊤ := by
    have hker : hMmu.highestWeightVec ∈ LieModuleHom.ker (eta' - c • eta) :=
      LieModuleHom.mem_ker.mpr hval
    have hspan_le : LieSubmodule.lieSpan R 𝔤 {hMmu.highestWeightVec} ≤
        LieModuleHom.ker (eta' - c • eta) := by
      apply LieSubmodule.lieSpan_le.mpr
      intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      exact hker
    exact eq_top_iff.mpr (hMmu.generates ▸ hspan_le)
  exact ⟨c, fun m => by
    have hm : m ∈ LieModuleHom.ker (eta' - c • eta) := hker_top ▸ LieSubmodule.mem_top m
    rw [LieModuleHom.mem_ker] at hm
    have : (eta' - c • eta) m = 0 := hm
    rwa [LieModuleHom.sub_apply, LieModuleHom.smul_apply, sub_eq_zero] at this⟩

/--
[IsVermaModule.universal_map'](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/CategoryO.lean)
-/
theorem TriangularDecomposition.IsVermaModule.universal_map'
    {R : Type*} [CommRing R]
    {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra R 𝔤]
    {Δ : TriangularDecomposition R 𝔤}
    {M : Type u_vm} [AddCommGroup M] [Module R M]
    [LieRingModule 𝔤 M] [LieModule R 𝔤 M]
    {wt : Δ.𝔥 →ₗ[R] R}
    (hM : IsVermaModule Δ M wt)
    {V : Type u_vm} [AddCommGroup V] [Module R V] [LieRingModule 𝔤 V] [LieModule R 𝔤 V]
    (v : V)
    (hv_wt : ∀ (h : Δ.𝔥), ⁅(h : 𝔤), v⁆ = wt h • v)
    (hv_npos : ∀ (e : Δ.𝔫_pos), ⁅(e : 𝔤), v⁆ = 0) :
    ∃ (η : M →ₗ⁅R, 𝔤⁆ V), η hM.highestWeightVec = v :=
  hM.universal_map V v hv_wt hv_npos

/--
[verma_hom_same_weight](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/CategoryO.lean)
-/
theorem verma_hom_same_weight
    {R : Type*} [CommRing R]
    {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra R 𝔤]
    {Δ : TriangularDecomposition R 𝔤}
    {Mmu : Type u_vhsw} [AddCommGroup Mmu] [Module R Mmu]
    [LieRingModule 𝔤 Mmu] [LieModule R 𝔤 Mmu]
    {Mlam : Type u_vhsw} [AddCommGroup Mlam] [Module R Mlam]
    [LieRingModule 𝔤 Mlam] [LieModule R 𝔤 Mlam]
    (wt : Δ.𝔥 →ₗ[R] R)
    (hMmu : IsVermaModule Δ Mmu wt)
    (hMlam : IsVermaModule Δ Mlam wt) :
    ∃ (eta : Mmu →ₗ⁅R, 𝔤⁆ Mlam), eta ≠ 0 := by
  obtain ⟨η, hη⟩ := hMmu.universal_map' hMlam.highestWeightVec
    hMlam.cartan_action hMlam.npos_action
  exact ⟨η, fun h => hMlam.hwv_ne_zero (by rw [← hη]; simp [h])⟩

/--
[IsInQPlus_antisymm_catO](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/CategoryO.lean)
-/
lemma IsInQPlus_antisymm_catO
    {R : Type*} [CommRing R]
    {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra R 𝔤]
    {Δ : TriangularDecomposition R 𝔤}
    (rd : PositiveRootData Δ)
    (μ : Δ.𝔥 →ₗ[R] R)
    (hpos : rd.IsInQPlus μ)
    (hneg : rd.IsInQPlus (-μ)) :
    μ = 0 := by
  classical
  obtain ⟨c, hc⟩ := hpos
  obtain ⟨d, hd⟩ := hneg
  by_contra hμ
  have hne : ∃ β ∈ rd.posRoots, c β ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact hμ (by rw [hc]; exact Finset.sum_eq_zero fun β hβ => by simp [hall β hβ])
  obtain ⟨β, hβ, hcβ⟩ := hne
  have hsum : ∑ α ∈ rd.posRoots, ((c α + d α) • α) = 0 := by
    have h0 : ∑ α ∈ rd.posRoots, (c α) • α + ∑ α ∈ rd.posRoots, (d α) • α = 0 := by
      rw [← hc, ← hd, add_neg_cancel]
    rw [← Finset.sum_add_distrib] at h0
    convert h0 using 1
    apply Finset.sum_congr rfl
    intro α _; rw [add_nsmul]
  have hextract := Finset.sum_erase_add _ (fun α => (c α + d α) • α) hβ
  rw [hsum] at hextract
  let c' : (Δ.𝔥 →ₗ[R] R) → ℕ := fun γ => if γ = β then 0 else c γ + d γ
  have hc'_sum : ∑ γ ∈ rd.posRoots, (c' γ) • γ =
      ∑ γ ∈ rd.posRoots.erase β, (c γ + d γ) • γ := by
    rw [← Finset.sum_erase_add _ _ hβ]
    simp only [c', ite_true, zero_smul, add_zero]
    apply Finset.sum_congr rfl
    intro γ hγ
    simp [Finset.ne_of_mem_erase hγ]
  have hkey : (-(↑(c β + d β) : ℤ)) • β = ∑ γ ∈ rd.posRoots, (c' γ) • γ := by
    rw [hc'_sum]
    have h1 : ∑ γ ∈ rd.posRoots.erase β, (c γ + d γ) • γ + (c β + d β) • β = 0 := hextract
    have h2 : ∑ γ ∈ rd.posRoots.erase β, (c γ + d γ) • γ = -((c β + d β) • β) :=
      eq_neg_of_add_eq_zero_left h1
    rw [h2, neg_zsmul, natCast_zsmul]
  have hn_neg : (-(↑(c β + d β) : ℤ)) < 0 := by
    have : 0 < c β := Nat.pos_of_ne_zero hcβ; omega
  exact rd.posRoots_pointed_cone β hβ _ hn_neg ⟨c', hkey⟩

/--
[CategoryO.exists_maximal_weight_vector](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/CategoryO.lean)
-/
theorem CategoryO.exists_maximal_weight_vector
    {R : Type*} [CommRing R]
    {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra R 𝔤]
    {Δ : TriangularDecomposition R 𝔤}
    {rd : PositiveRootData Δ}
    {M : Type*} [AddCommGroup M] [Module R M]
    [LieRingModule 𝔤 M] [LieModule R 𝔤 M]
    (hM : IsCategoryO Δ rd M) [Nontrivial M] :
    ∃ (v : M) (μ : Δ.𝔥 →ₗ[R] R),
      v ≠ 0 ∧
      (∀ (h : Δ.𝔥), ⁅(h : 𝔤), v⁆ = μ h • v) ∧
      (∀ (ν : Δ.𝔥 →ₗ[R] R) (w : M),
        (∀ (h : Δ.𝔥), ⁅(h : 𝔤), w⁆ = ν h • w) →
        rd.IsInQPlus (ν - μ) → ν ≠ μ → w = 0) := by
  classical
  obtain ⟨m, hm_ne⟩ := exists_ne (0 : M)
  obtain ⟨S, wv, hm_decomp⟩ := hM.weight_decomp m
  have hS_ne : ∃ μ₀ ∈ S, (wv μ₀ : M) ≠ 0 := by
    by_contra hall
    push_neg at hall
    apply hm_ne
    rw [hm_decomp]
    exact Finset.sum_eq_zero fun μ hμ => hall μ hμ
  obtain ⟨μ₀, hμ₀_mem, hv₀_ne⟩ := hS_ne
  have hμ₀_wt : μ₀ ∈ weights Δ M := by
    rw [weights, Set.mem_setOf_eq]
    intro h
    apply hv₀_ne
    rw [Submodule.eq_bot_iff] at h
    exact h _ (wv μ₀).prop
  obtain ⟨bds, hbds⟩ := hM.weight_bound
  have hcontain : ∀ μ ∈ weights Δ M,
      ∃ wt ∈ bds, rd.IsInQPlus (wt - μ) := hbds
  let T_map : (Δ.𝔥 →ₗ[R] R) → Finset (Δ.𝔥 →ₗ[R] R) :=
    fun wt => (rd.cone_inter_finite wt wt).choose
  have hT_map_spec : ∀ wt, ∀ γ,
      (∃ c : _ → ℕ, wt - γ = ∑ α ∈ rd.posRoots, (c α) • α) →
      (∃ c : _ → ℕ, wt - γ = ∑ α ∈ rd.posRoots, (c α) • α) →
      γ ∈ T_map wt :=
    fun wt => (rd.cone_inter_finite wt wt).choose_spec
  let T : Finset (Δ.𝔥 →ₗ[R] R) := bds.biUnion (fun wt => T_map wt)
  have hweights_in_T : ∀ μ ∈ weights Δ M, μ ∈ T := by
    intro μ hμ
    obtain ⟨wt, hwt_mem, hwt_bound⟩ := hcontain μ hμ
    obtain ⟨c, hc⟩ := hwt_bound
    have hγ_in : μ ∈ T_map wt := by
      exact hT_map_spec wt μ ⟨c, hc⟩ ⟨c, hc⟩
    exact Finset.mem_biUnion.mpr ⟨wt, hwt_mem, hγ_in⟩
  let T_wt : Finset (Δ.𝔥 →ₗ[R] R) := T.filter (fun μ => μ ∈ weights Δ M)
  have hT_wt_ne : T_wt.Nonempty := by
    exact ⟨μ₀, Finset.mem_filter.mpr ⟨hweights_in_T μ₀ hμ₀_wt, hμ₀_wt⟩⟩
  letI : LE (Δ.𝔥 →ₗ[R] R) := ⟨fun μ ν => rd.IsInQPlus (ν - μ)⟩
  letI : IsTrans (Δ.𝔥 →ₗ[R] R) LE.le := ⟨by
    intro μ ν ξ hμν hνξ
    show rd.IsInQPlus (ξ - μ)
    exact rd.IsInQPlus_trans ξ ν μ hνξ hμν⟩
  obtain ⟨μ, hμ_mem, hμ_max⟩ := Finset.exists_maximal hT_wt_ne
  rw [Finset.mem_filter] at hμ_mem
  have hμ_wt : μ ∈ weights Δ M := hμ_mem.2
  rw [weights, Set.mem_setOf_eq] at hμ_wt
  rw [Submodule.ne_bot_iff] at hμ_wt
  obtain ⟨v, hv_mem, hv_ne⟩ := hμ_wt
  have hv_wt : ∀ (h : Δ.𝔥), ⁅(h : 𝔤), v⁆ = μ h • v := hv_mem
  refine ⟨v, μ, hv_ne, hv_wt, ?_⟩
  intro ν w hw_wt hν_above hν_ne
  by_contra hw_ne
  push_neg at hw_ne
  have hν_wt : ν ∈ weights Δ M := by
    rw [weights, Set.mem_setOf_eq]
    intro h
    apply hw_ne
    rw [Submodule.eq_bot_iff] at h
    exact h _ hw_wt
  have hν_in_T : ν ∈ T := hweights_in_T ν hν_wt
  have hν_in_T_wt : ν ∈ T_wt := Finset.mem_filter.mpr ⟨hν_in_T, hν_wt⟩
  have hμ_le_ν : (μ : Δ.𝔥 →ₗ[R] R) ≤ ν := hν_above
  have hν_le_μ : (ν : Δ.𝔥 →ₗ[R] R) ≤ μ := hμ_max hν_in_T_wt hμ_le_ν
  have hνμ_zero : ν - μ = 0 := by
    exact IsInQPlus_antisymm_catO rd (ν - μ) hν_above (by rwa [neg_sub])
  have : ν = μ := sub_eq_zero.mp hνμ_zero
  exact hν_ne this

/--
[root_vec_raises_weight_local](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/CategoryO.lean)
-/
lemma root_vec_raises_weight_local
    {R : Type*} [CommRing R]
    {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra R 𝔤]
    {Δ : TriangularDecomposition R 𝔤}
    {rd : PositiveRootData Δ}
    {M : Type*} [AddCommGroup M] [Module R M]
    [LieRingModule 𝔤 M] [LieModule R 𝔤 M]
    (α : Δ.𝔥 →ₗ[R] R) (hα : α ∈ rd.posRoots)
    (μ : Δ.𝔥 →ₗ[R] R) (w : M)
    (hw_wt : ∀ (h : Δ.𝔥), ⁅(h : 𝔤), w⁆ = μ h • w) :
    ∀ (h : Δ.𝔥), ⁅(h : 𝔤), (⁅(↑(rd.posRootVec α hα) : 𝔤), w⁆ : M)⁆ =
      (α + μ) h • ⁅(↑(rd.posRootVec α hα) : 𝔤), w⁆ := by
  intro h
  have hleibniz := leibniz_lie (h : 𝔤) (↑(rd.posRootVec α hα) : 𝔤) w
  have hroot := rd.posRootVec_weight α hα h
  have hwt := hw_wt h
  rw [hroot, hwt] at hleibniz
  rw [smul_lie, LieModule.lie_smul] at hleibniz
  rw [hleibniz]
  simp only [LinearMap.add_apply]
  rw [← add_smul]

/--
[CategoryO.exists_singular_vector](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/CategoryO.lean)
-/
theorem CategoryO.exists_singular_vector
    {R : Type*} [CommRing R]
    {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra R 𝔤]
    {Δ : TriangularDecomposition R 𝔤}
    {rd : PositiveRootData Δ}
    {M : Type*} [AddCommGroup M] [Module R M]
    [LieRingModule 𝔤 M] [LieModule R 𝔤 M]
    (hM : IsCategoryO Δ rd M) [Nontrivial M] :
    ∃ (v : M) (lam : Δ.𝔥 →ₗ[R] R),
      v ≠ 0 ∧
      (∀ (h : Δ.𝔥), ⁅(h : 𝔤), v⁆ = lam h • v) ∧
      (∀ (e : Δ.𝔫_pos), ⁅(e : 𝔤), v⁆ = 0) := by
  classical
  obtain ⟨v, μ, hv_ne, hv_wt, hμ_max⟩ := CategoryO.exists_maximal_weight_vector hM
  refine ⟨v, μ, hv_ne, hv_wt, ?_⟩
  intro e
  obtain ⟨c, hc⟩ := rd.npos_span e
  have hew : (⁅(e : 𝔤), v⁆ : M) =
      ∑ x ∈ rd.posRoots.attach, c x.1 x.2 • ⁅(↑(rd.posRootVec x.1 x.2) : 𝔤), v⁆ := by
    conv_lhs => rw [show (e : 𝔤) = ∑ x ∈ rd.posRoots.attach,
      c x.1 x.2 • (↑(rd.posRootVec x.1 x.2) : 𝔤) from hc]
    rw [sum_lie]
    congr 1
    ext x
    rw [smul_lie]
  have hzero : ∀ (x : { x // x ∈ rd.posRoots }),
      ⁅(↑(rd.posRootVec x.1 x.2) : 𝔤), v⁆ = (0 : M) := by
    intro ⟨α, hα⟩
    apply hμ_max (α + μ)
    · exact root_vec_raises_weight_local α hα μ v hv_wt
    · show rd.IsInQPlus (α + μ - μ)
      rw [add_sub_cancel_right]
      exact ⟨fun β => if β = α then 1 else 0, by simp [Finset.sum_ite_eq', hα]⟩
    · intro heq
      apply rd.posRoots_ne_zero α hα
      have : α + μ - μ = μ - μ := by rw [heq]
      simp [add_sub_cancel_right, sub_self] at this
      exact this
  rw [hew]
  simp only [hzero, smul_zero, Finset.sum_const_zero]

/--
[CategoryO.simple_objects_are_highest_weight](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/CategoryO.lean)
-/
theorem CategoryO.simple_objects_are_highest_weight
    {R : Type*} [CommRing R]
    {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra R 𝔤]
    {Δ : TriangularDecomposition R 𝔤}
    {rd : PositiveRootData Δ}
    {M : Type*} [AddCommGroup M] [Module R M]
    [LieRingModule 𝔤 M] [LieModule R 𝔤 M]
    (hM : IsCategoryO Δ rd M)
    (hirr : LieModule.IsIrreducible R 𝔤 M) :
    ∃ (lam : Δ.𝔥 →ₗ[R] R),
      Nonempty (IsHighestWeightModule Δ M lam) := by
  haveI : LieModule.IsIrreducible R 𝔤 M := hirr
  haveI : Nontrivial M := LieModule.nontrivial_of_isIrreducible R 𝔤 M
  obtain ⟨v, lam, hv_ne, hv_weight, hv_killed⟩ :=
    CategoryO.exists_singular_vector hM (M := M)
  have hgen : LieSubmodule.lieSpan R 𝔤 {v} = ⊤ := by
    have hspan_ne_bot : LieSubmodule.lieSpan R 𝔤 {v} ≠ ⊥ := by
      intro h
      have := (LieSubmodule.lieSpan_eq_bot_iff R 𝔤 M).mp h v (Set.mem_singleton v)
      exact hv_ne this
    exact (hirr.eq_bot_or_eq_top _).resolve_left hspan_ne_bot
  exact ⟨lam, ⟨{
    highestWeightVec := v
    hwv_ne_zero := hv_ne
    cartan_action := hv_weight
    npos_action := hv_killed
    generates := hgen
  }⟩⟩

/--
[WeylStabilizer_mul_closed](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/CategoryO.lean)
-/
lemma WeylStabilizer_mul_closed
    {R : Type*} [CommRing R]
    {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra R 𝔤]
    {Δ : TriangularDecomposition R 𝔤}
    (rd : PositiveRootData Δ)
    (wg : WeylGroupData Δ)
    (x : Δ.𝔥 →ₗ[R] R)
    {w₁ w₂ : wg.W}
    (h₁ : w₁ ∈ WeylStabilizer rd wg x)
    (h₂ : w₂ ∈ WeylStabilizer rd wg x) :
    w₁ * w₂ ∈ WeylStabilizer rd wg x := by
  show wg.dualAction (w₁ * w₂) x = x
  rw [wg.dualAction_mul, h₂, h₁]

/--
[RootSystemWithReflections.dualAction_mul](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/CategoryO.lean)
-/
theorem RootSystemWithReflections.dualAction_mul
    {R : Type*} [CommRing R]
    {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra R 𝔤]
    {Δ : TriangularDecomposition R 𝔤}
    {rd : PositiveRootData Δ}
    {wg : WeylGroupData Δ}
    (_rs : RootSystemWithReflections rd wg)
    (w₁ w₂ : wg.W) (μ : Δ.𝔥 →ₗ[R] R) :
    wg.dualAction (w₁ * w₂) μ = wg.dualAction w₁ (wg.dualAction w₂ μ) :=
  wg.dualAction_mul w₁ w₂ μ

/--
[WeylStabilizerModQ_mul_closed](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/CategoryO.lean)
-/
lemma WeylStabilizerModQ_mul_closed
    {R : Type*} [CommRing R]
    {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra R 𝔤]
    {Δ : TriangularDecomposition R 𝔤}
    (rd : PositiveRootData Δ)
    (wg : WeylGroupData Δ)
    (rs : RootSystemWithReflections rd wg)
    (x : Δ.𝔥 →ₗ[R] R)
    {w₁ w₂ : wg.W}
    (h₁ : w₁ ∈ WeylStabilizerModQ rd wg x)
    (h₂ : w₂ ∈ WeylStabilizerModQ rd wg x) :
    w₁ * w₂ ∈ WeylStabilizerModQ rd wg x := by
  obtain ⟨c₁, hc₁⟩ := h₁
  obtain ⟨c₂, hc₂⟩ := h₂
  obtain ⟨c₂', hc₂'⟩ := rs.dualAction_rootLattice w₁ c₂
  refine ⟨fun α => c₁ α + c₂' α, ?_⟩
  have hmul := rs.dualAction_mul w₁ w₂ x
  have hsub := rs.dualAction_sub w₁ (wg.dualAction w₂ x) x
  have hkey : wg.dualAction w₁ (wg.dualAction w₂ x - x) =
    wg.dualAction w₁ (wg.dualAction w₂ x) - wg.dualAction w₁ x := hsub
  rw [hc₂] at hkey
  rw [hc₂'] at hkey
  have : wg.dualAction (w₁ * w₂) x - x =
    (wg.dualAction w₁ (wg.dualAction w₂ x) - wg.dualAction w₁ x) +
    (wg.dualAction w₁ x - x) := by
    rw [hmul]
    abel
  rw [this, ← hkey, hc₁, ← Finset.sum_add_distrib]
  congr 1
  funext α
  show c₂' α • α + c₁ α • α = (c₁ α + c₂' α) • α
  rw [add_comm (c₁ α) (c₂' α), add_zsmul]

/--
[weyl_generated_by_root_reflections](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/CategoryO.lean)
-/
theorem weyl_generated_by_root_reflections
    {R : Type*} [CommRing R]
    {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra R 𝔤]
    {Δ : TriangularDecomposition R 𝔤}
    (rd : PositiveRootData Δ)
    (wg : WeylGroupData Δ)
    (rs : RootSystemWithReflections rd wg) :
    ∀ w : wg.W, ∃ (n : ℕ) (αs : Fin n → Δ.𝔥 →ₗ[R] R),
      (∀ i, αs i ∈ rs.allRoots) ∧
      w = (List.ofFn (fun i => rs.reflection (αs i))).prod :=
  fun w => rs.generated_by_reflections w

/--
[Wx_roots_form_root_system](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/CategoryO.lean)
-/
theorem Wx_roots_form_root_system
    {R : Type*} [CommRing R]
    {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra R 𝔤]
    {Δ : TriangularDecomposition R 𝔤}
    (rd : PositiveRootData Δ)
    (wg : WeylGroupData Δ)
    (rs : RootSystemWithReflections rd wg)
    (x : Δ.𝔥 →ₗ[R] R) :
    IsRootSubsystem rd wg rs (rootsOfStabilizer rd wg rs x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    intro α hα
    exact hα.1
  ·
    intro h0
    have h0_in : (0 : Δ.𝔥 →ₗ[R] R) ∈ rs.allRoots := h0.1
    rcases rs.roots_pos_or_neg 0 h0_in with hp | hn
    · exact absurd rfl (rd.posRoots_ne_zero 0 hp)
    · simp at hn
      exact absurd rfl (rd.posRoots_ne_zero 0 hn)
  ·
    intro α hα
    refine ⟨rs.allRoots_neg_closed α hα.1, ?_⟩
    rw [rs.reflection_neg α hα.1]
    exact hα.2
  ·
    intro α hα β hβ
    have h_root : wg.dualAction (rs.reflection α) β ∈ rs.allRoots :=
      rs.allRoots_reflection_closed α hα.1 β hβ.1
    refine ⟨h_root, ?_⟩
    rw [← rs.reflection_conjugation α hα.1 β hβ.1]
    exact WeylStabilizerModQ_mul_closed rd wg rs x
      (WeylStabilizerModQ_mul_closed rd wg rs x hα.2 hβ.2)
      hα.2

/--
[Rx_dual_is_root_subsystem](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/CategoryO.lean)
-/
theorem Rx_dual_is_root_subsystem
    {R : Type*} [CommRing R]
    {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra R 𝔤]
    {Δ : TriangularDecomposition R 𝔤}
    (rd : PositiveRootData Δ)
    (wg : WeylGroupData Δ)
    (rs : RootSystemWithReflections rd wg)
    (x : Δ.𝔥 →ₗ[R] R) :

    ∀ h : Δ.𝔥,
      h ∈ corootsOf rs (rootsOfStabilizer rd wg rs x) ↔
        (h ∈ Submodule.span ℤ (corootsOf rs (rootsOfStabilizer rd wg rs x)) ∧
         h ∈ corootsOf rs (↑rs.allRoots : Set (Δ.𝔥 →ₗ[R] R))) := by
  intro h
  constructor
  ·
    intro hh
    constructor
    · exact Submodule.subset_span hh
    · obtain ⟨α, hα_mem, hα_eq⟩ := hh
      refine ⟨α, ?_, hα_eq⟩
      simp only [Finset.mem_coe]
      exact hα_mem.1
  ·
    intro ⟨h_span, h_all⟩
    obtain ⟨β, hβ_all, hβ_eq⟩ := h_all
    simp only [Finset.mem_coe] at hβ_all
    refine ⟨β, ⟨hβ_all, ?_⟩, hβ_eq⟩
    have h_int_stab : ∀ (α : Δ.𝔥 →ₗ[R] R), α ∈ rootsOfStabilizer rd wg rs x →
        ∃ (n : ℤ), x (rs.coroot α) = (n : R) := by
      intro α hα
      apply rs.pairing_integral α hα.1 x
      obtain ⟨c, hc⟩ := hα.2
      have hrefl := rs.reflection_formula α hα.1 x
      have : wg.dualAction (rs.reflection α) x - x = -(x (rs.coroot α)) • α := by
        rw [hrefl]
        rw [sub_sub_cancel_left]
        exact (neg_smul (x (rs.coroot α)) α).symm
      rw [← this]
      exact ⟨c, hc⟩
    have h_int_beta : ∃ (N : ℤ), x (rs.coroot β) = (N : R) := by
      let S : Submodule ℤ Δ.𝔥 :=
        { carrier := {v : Δ.𝔥 | ∃ (n : ℤ), x v = (n : R)}
          add_mem' := by
            intro a b ⟨na, ha⟩ ⟨nb, hb⟩
            exact ⟨na + nb, by rw [map_add, ha, hb, Int.cast_add]⟩
          zero_mem' := ⟨0, by simp⟩
          smul_mem' := by
            intro m v ⟨n, hn⟩
            refine ⟨m * n, ?_⟩
            show x ((m : ℤ) • v) = ((m * n : ℤ) : R)
            rw [← Int.cast_smul_eq_zsmul R m v, map_smul, hn, Int.cast_mul, smul_eq_mul] }
      have h_sub : corootsOf rs (rootsOfStabilizer rd wg rs x) ⊆ S := by
        intro v hv
        obtain ⟨α, hα_mem, hα_eq⟩ := hv
        rw [hα_eq]
        exact h_int_stab α hα_mem
      rw [hβ_eq] at h_span
      exact Submodule.span_le.mpr h_sub h_span
    obtain ⟨N, hN⟩ := h_int_beta
    show rs.reflection β ∈ WeylStabilizerModQ rd wg x
    rw [WeylStabilizerModQ]
    simp only [Set.mem_setOf_eq]
    have hreflβ := rs.reflection_formula β hβ_all x
    have hdiff : wg.dualAction (rs.reflection β) x - x = -(x (rs.coroot β)) • β := by
      rw [hreflβ]
      rw [sub_sub_cancel_left]
      exact (neg_smul (x (rs.coroot β)) β).symm
    rw [hdiff, hN]
    have h_zsmul : -((N : R)) • β = (-N : ℤ) • β := by
      rw [← Int.cast_neg]
      exact Int.cast_smul_eq_zsmul R (-N) β
    rw [h_zsmul]
    rcases rs.roots_pos_or_neg β hβ_all with h_pos | h_neg
    ·
      classical
      refine ⟨fun γ => if γ = β then -N else 0, ?_⟩
      rw [Finset.sum_eq_single β
        (fun γ _ hγ => by simp [hγ])
        (fun hβ => absurd h_pos hβ)]
      simp
    ·
      classical
      refine ⟨fun γ => if γ = -β then N else 0, ?_⟩
      rw [Finset.sum_eq_single (-β)
        (fun γ _ hγ => by simp [hγ])
        (fun hβ => absurd h_neg hβ)]
      simp

end
