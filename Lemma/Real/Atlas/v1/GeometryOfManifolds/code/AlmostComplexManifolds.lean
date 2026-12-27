module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Structure.v1.Atlas.GeometryOfManifolds.code.AlmostComplexManifolds.Part4
import all Def.v1.Atlas.GeometryOfManifolds.code.AlmostComplexManifolds.Part3
open DifferentialFormSpace SymplecticLinearAlgebra
attribute [local instance_reducible, local instance] HasTangentSpaces.instACG HasTangentSpaces.instMod
attribute [local instance] HasTangentSpaces.instFD


public abbrev polar_decomp_compatible_acs
  {Ω : ℕ → Type*}
  [inst : DifferentialFormSpace Ω VF]
  [ht : HasTangentSpaces Ω VF]
  {S : SymplecticManifold Ω VF} :
-- imply
  ∃ J : AlmostComplexStr (inst := inst), IsCompatibleACS S J := by
-- proof
  have h_sympl : ∀ x : ht.M, IsSymplecticForm (ht.eval₂ x S.ω) :=
    ht.eval_is_symplectic S
  have h_pw : ∀ x : ht.M,
    ∃ Jx : ht.TangentSpaceAt x →ₗ[ℝ] ht.TangentSpaceAt x,
      IsCompatibleComplexStr (ht.eval₂ x S.ω) Jx :=
    fun x => exists_compatible_complex_structure (h_sympl x)
  let Jfam : ∀ x : ht.M, ht.TangentSpaceAt x →ₗ[ℝ] ht.TangentSpaceAt x :=
    fun x => (h_pw x).choose
  have hJfam : ∀ x, IsCompatibleComplexStr (ht.eval₂ x S.ω) (Jfam x) :=
    fun x => (h_pw x).choose_spec
  let J_global : VF → VF := ht.liftJ Jfam
  refine ⟨⟨J_global, ?_⟩, ⟨?_, ?_⟩⟩
  · exact ht.lift_sq_neg Jfam (fun x => (hJfam x).complex_str)
  · exact ht.lift_preserves S Jfam (fun x u v => (hJfam x).preserves u v)
  · exact ht.lift_taming S Jfam (fun x v hv => (hJfam x).positive v hv)

public abbrev polar_decomp_path_zero
  [AddCommGroup V]
  [Module ℝ V]
  [FiniteDimensional ℝ V]
  {ω : LinearMap.BilinForm ℝ V}
  {J₀ J₁ : CompatibleComplexStructureSpace ω}
-- given
  (hω : IsSymplecticForm ω) :
-- imply
  polar_decomp_path hω J₀ J₁ ⟨0, le_refl _, zero_le_one⟩ = J₀ := by
-- proof
  simp only [polar_decomp_path]
  apply Subtype.ext
  simp
  exact (polar_decomposition_compatible_J hω).choose_spec.2 J₀.val J₀.property

public abbrev polar_decomp_path_one
  [AddCommGroup V]
  [Module ℝ V]
  [FiniteDimensional ℝ V]
  {ω : LinearMap.BilinForm ℝ V}
  {J₀ J₁ : CompatibleComplexStructureSpace ω}
-- given
  (hω : IsSymplecticForm ω) :
-- imply
  polar_decomp_path hω J₀ J₁ ⟨1, zero_le_one, le_refl _⟩ = J₁ := by
-- proof
  simp only [polar_decomp_path]
  apply Subtype.ext
  simp
  exact (polar_decomposition_compatible_J hω).choose_spec.2 J₁.val J₁.property

public abbrev compatible_forms_convex_closed
  {Ω : ℕ → Type*}
  [inst : DifferentialFormSpace Ω VF]
  {S₀ S₁ : SymplecticManifold Ω VF}
  {t : ℝ} :
-- imply
  inst.d ((1 - t) • S₀.ω + t • S₁.ω) = 0 := by
-- proof
  rw [inst.d_add, inst.d_smul, inst.d_smul, S₀.closed, S₁.closed,
    smul_zero, smul_zero, add_zero]

public abbrev compatible_forms_convex_compat
  {Ω : ℕ → Type*}
  [inst : DifferentialFormSpace Ω VF]
  {S₀ S₁ : SymplecticManifold Ω VF}
  {t : ℝ}
-- given
  (J : AlmostComplexStr (inst := inst))
  (h₀ : IsCompatibleACS S₀ J)
  (h₁ : IsCompatibleACS S₁ J) :
-- imply
  ∀ u v : VF, inst.ι (J.J u) (inst.ι (J.J v) ((1 - t) • S₀.ω + t • S₁.ω)) = inst.ι u (inst.ι v ((1 - t) • S₀.ω + t • S₁.ω)) := by
-- proof
  intro u v
  simp only [inst.ι_add, inst.ι_smul]
  rw [h₀.preserves u v, h₁.preserves u v]

public abbrev ι_neg {Ω : ℕ → Type*} [inst : DifferentialFormSpace Ω VF]
-- given
  (X : VF) {p : ℕ} (α : Ω (p + 1)) :
-- imply
  inst.ι X (-α) = -inst.ι X α := by
-- proof
  have h := inst.ι_smul X (-1 : ℝ) α
  simp only [neg_one_smul] at h; exact h

public abbrev ι_sub {Ω : ℕ → Type*} [inst : DifferentialFormSpace Ω VF]
-- given
  (X : VF) {p : ℕ} (α β : Ω (p + 1)) :
-- imply
  inst.ι X (α - β) = inst.ι X α - inst.ι X β := by
-- proof
  rw [sub_eq_add_neg, inst.ι_add, ι_neg, ← sub_eq_add_neg]

public abbrev compatible_forms_convex_nondeg
  {Ω : ℕ → Type*}
  [inst : DifferentialFormSpace Ω VF]
  [hp : HasPositivity (Ω 0)]
  {S₀ S₁ : SymplecticManifold Ω VF}
  {t : ℝ}
-- given
  (J : AlmostComplexStr (inst := inst))
  (ht₀ : IsTaming S₀ J)
  (ht₁ : IsTaming S₁ J)
  (ht : t ∈ Set.Icc 0 1) :
-- imply
  Function.Injective (fun X : VF => inst.ι X ((1 - t) • S₀.ω + t • S₁.ω)) := by
-- proof
  intro X Y hXY
  by_contra hne
  have hdiff : (1 - t) • (inst.ι X S₀.ω - inst.ι Y S₀.ω) + t • (inst.ι X S₁.ω - inst.ι Y S₁.ω) = (0 : Ω 1) := by
    have h_sub : inst.ι X ((1 - t) • S₀.ω + t • S₁.ω) - inst.ι Y ((1 - t) • S₀.ω + t • S₁.ω) = 0 :=
      sub_eq_zero.mpr hXY
    simp only [inst.ι_add, inst.ι_smul] at h_sub
    have h_eq : (1 - t) • inst.ι X S₀.ω + t • inst.ι X S₁.ω =
      (1 - t) • inst.ι Y S₀.ω + t • inst.ι Y S₁.ω :=
      sub_eq_zero.mp h_sub
    have h_rearr : (1 - t) • (inst.ι X S₀.ω - inst.ι Y S₀.ω) + t • (inst.ι X S₁.ω - inst.ι Y S₁.ω) =
      (1 - t) • inst.ι X S₀.ω + t • inst.ι X S₁.ω - ((1 - t) • inst.ι Y S₀.ω + t • inst.ι Y S₁.ω) := by
      simp only [smul_sub]; abel
    rw [h_rearr, h_eq, sub_self]
  have heval : inst.ι (J.J X) ((1 - t) • (inst.ι X S₀.ω - inst.ι Y S₀.ω) + t • (inst.ι X S₁.ω - inst.ι Y S₁.ω)) = (0 : Ω 0) := by
    rw [hdiff]; exact ι_zero_val _
  rw [inst.ι_add, inst.ι_smul, inst.ι_smul] at heval
  have pos₀ := ht₀.taming X Y hne
  have pos₁ := ht₁.taming X Y hne
  obtain ⟨h0, h1⟩ := ht
  obtain ht0 | ht0 := em (t = 0)
  ·
    subst ht0
    simp only [sub_zero, one_smul, zero_smul, add_zero] at heval
    exact hp.pos_nonzero _ pos₀ heval
  ·
    obtain ht1 | ht1 := em (t = 1)
    ·
      subst ht1
      simp only [sub_self, zero_smul, one_smul, zero_add] at heval
      exact hp.pos_nonzero _ pos₁ heval
    ·
      exact hp.pos_nonzero _ (hp.pos_add _ _ (hp.pos_smul_pos _ _ (by linarith [lt_of_le_of_ne h1 ht1]) pos₀) (hp.pos_smul_pos _ _ (lt_of_le_of_ne h0 (Ne.symm ht0)) pos₁)) heval

public abbrev compatible_forms_convex_taming
  {Ω : ℕ → Type*}
  [inst : DifferentialFormSpace Ω VF]
  [hp : HasPositivity (Ω 0)]
  {S₀ S₁ : SymplecticManifold Ω VF}
  {t : ℝ}
-- given
  (J : AlmostComplexStr (inst := inst))
  (ht₀ : IsTaming S₀ J)
  (ht₁ : IsTaming S₁ J)
  (ht : t ∈ Set.Icc 0 1) :
-- imply
  IsTaming (⟨(1 - t) • S₀.ω + t • S₁.ω, compatible_forms_convex_closed (S₀ := S₀) (S₁ := S₁) (t := t), compatible_forms_convex_nondeg (S₀ := S₀) (S₁ := S₁) (t := t) J ht₀ ht₁ ht⟩ : SymplecticManifold Ω VF) J := by
-- proof
  constructor
  intro X Y hne
  show hp.IsPositive (inst.ι (J.J X) (inst.ι X ((1 - t) • S₀.ω + t • S₁.ω) - inst.ι Y ((1 - t) • S₀.ω + t • S₁.ω)))
  have hexpand : inst.ι X ((1 - t) • S₀.ω + t • S₁.ω) - inst.ι Y ((1 - t) • S₀.ω + t • S₁.ω) =
      (1 - t) • (inst.ι X S₀.ω - inst.ι Y S₀.ω) + t • (inst.ι X S₁.ω - inst.ι Y S₁.ω) := by
    simp only [inst.ι_add, inst.ι_smul, smul_sub]; abel
  rw [hexpand, inst.ι_add, inst.ι_smul, inst.ι_smul]
  have pos₀ := ht₀.taming X Y hne
  have pos₁ := ht₁.taming X Y hne
  obtain ⟨h0, h1⟩ := ht
  obtain ht0 | ht0 := em (t = 0)
  ·
    subst ht0
    simp only [sub_zero, one_smul, zero_smul, add_zero]
    exact pos₀
  ·
    obtain ht1 | ht1 := em (t = 1)
    ·
      subst ht1
      simp only [sub_self, zero_smul, one_smul, zero_add]
      exact pos₁
    ·
      exact hp.pos_add _ _ (hp.pos_smul_pos _ _ (by linarith [lt_of_le_of_ne h1 ht1]) pos₀) (hp.pos_smul_pos _ _ (lt_of_le_of_ne h0 (Ne.symm ht0)) pos₁)

public abbrev DFSMorphism.pullback_zero'
  {Ω_M : ℕ → Type*}
  {Ω_X : ℕ → Type*}
  [inst_M : DifferentialFormSpace Ω_M VF_M]
  [inst_X : DifferentialFormSpace Ω_X VF_X]
  {i : DFSMorphism Ω_X VF_X Ω_M VF_M}
  {p : ℕ} :
-- imply
  i.pullback (0 : Ω_M p) = 0 := by
-- proof
  have := i.pullback_smul (0 : ℝ) (0 : Ω_M p)
  simp only [zero_smul] at this; exact this

public abbrev DFSMorphism.pullback_closed'
  {Ω_M : ℕ → Type*}
  {Ω_X : ℕ → Type*}
  [inst_M : DifferentialFormSpace Ω_M VF_M]
  [inst_X : DifferentialFormSpace Ω_X VF_X]
  {i : DFSMorphism Ω_X VF_X Ω_M VF_M}
  {p : ℕ}
  {α : Ω_M p}
-- given
  (hclosed : inst_M.d α = 0) :
-- imply
  inst_X.d (i.pullback α) = 0 := by
-- proof
  rw [← i.pullback_comm_d, hclosed, i.pullback_zero']

public abbrev DFSMorphism.pullback_sub'
  {Ω_M : ℕ → Type*}
  {Ω_X : ℕ → Type*}
  [inst_M : DifferentialFormSpace Ω_M VF_M]
  [inst_X : DifferentialFormSpace Ω_X VF_X]
  {i : DFSMorphism Ω_X VF_X Ω_M VF_M}
  {p : ℕ}
  {α β : Ω_M p} :
-- imply
  i.pullback (α - β) = i.pullback α - i.pullback β := by
-- proof
  rw [sub_eq_add_neg, sub_eq_add_neg]
  rw [show (-β : Ω_M p) = (-1 : ℝ) • β by simp only [neg_one_smul]]
  rw [i.pullback_add, i.pullback_smul]
  simp only [neg_one_smul]

public abbrev acs_submanifold_symplectic
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ω : PointwiseSymplecticForm I M}
  {J : AlmostComplexStructure I M}
  {x : M}
  {W : Submodule ℝ (TangentSpace I x)}
-- given
  (hcompat : IsCompatibleACS_Mathlib I M ω J)
  (hJ_inv : ∀ v ∈ W, (J.J x) v ∈ W) :
-- imply
  ∀ v ∈ W, v ≠ 0 → ∃ w ∈ W, ω.form x v w ≠ 0 := by
-- proof
  intro v hv hv_ne
  exact ⟨(J.J x) v, hJ_inv v hv, ne_of_gt (hcompat.taming x v hv_ne)⟩

public abbrev compRight_injective_of_symplectic_eq
  [AddCommGroup V]
  [Module ℝ V]
  {ω : LinearMap.BilinForm ℝ V}
  {J₁ J₂ : V →ₗ[ℝ] V}
-- given
  (hω : IsSymplecticForm ω)
  (h : ω.compRight J₁ = ω.compRight J₂) :
-- imply
  J₁ = J₂ := by
-- proof
  apply compRight_injective_of_symplectic hω h

public abbrev polar_decomposition_compatible_J_eq
  [AddCommGroup V]
  [Module ℝ V]
  [FiniteDimensional ℝ V]
  {ω : LinearMap.BilinForm ℝ V}
-- given
  (hω : IsSymplecticForm ω) :
-- imply
  ∃ polar : LinearMap.BilinForm ℝ V → V →ₗ[ℝ] V, (∀ g, IsCompatibleComplexStr ω (polar g)) ∧ (∀ J : V →ₗ[ℝ] V, IsCompatibleComplexStr ω J → polar (ω.compRight J) = J) := by
-- proof
  apply polar_decomposition_compatible_J hω

public abbrev pointwise_form_is_symplectic_eq
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ω : PointwiseSymplecticForm I M}
  {x : M} :
-- imply
  IsSymplecticForm (ω.form x) := by
-- proof
  apply pointwise_form_is_symplectic ω x

/--
[polar_decomp_compatible_acs](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/AlmostComplexManifolds.lean)
-/
@[path]
private lemma main
  {Ω : ℕ → Type*} [inst : DifferentialFormSpace Ω VF] [HasTangentSpaces Ω VF]
  {S : SymplecticManifold Ω VF} :
-- imply
  ∃ J : AlmostComplexStr (inst := inst), IsCompatibleACS S J :=
-- proof
  polar_decomp_compatible_acs (S := S)

/--
[polar_decomp_path_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/AlmostComplexManifolds.lean)
-/
@[path]
private lemma polar_decomp_path_zero_path
  [AddCommGroup V]
  [Module ℝ V]
  [FiniteDimensional ℝ V]
  {ω : LinearMap.BilinForm ℝ V}
  {J₀ J₁ : CompatibleComplexStructureSpace ω}
-- given
  (h_ω : IsSymplecticForm ω) :
-- imply
  polar_decomp_path h_ω J₀ J₁ ⟨0, le_refl _, zero_le_one⟩ = J₀ :=
-- proof
  polar_decomp_path_zero (ω := ω) (J₀ := J₀) (J₁ := J₁) h_ω

/--
[polar_decomp_path_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/AlmostComplexManifolds.lean)
-/
@[path]
private lemma polar_decomp_path_one_path
  [AddCommGroup V]
  [Module ℝ V]
  [FiniteDimensional ℝ V]
  {ω : LinearMap.BilinForm ℝ V}
  {J₀ J₁ : CompatibleComplexStructureSpace ω}
-- given
  (h_ω : IsSymplecticForm ω) :
-- imply
  polar_decomp_path h_ω J₀ J₁ ⟨1, zero_le_one, le_refl _⟩ = J₁ :=
-- proof
  polar_decomp_path_one (ω := ω) (J₀ := J₀) (J₁ := J₁) h_ω

/--
[compatible_forms_convex_closed](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/AlmostComplexManifolds.lean)
-/
@[path]
private lemma compatible_forms_convex_closed_path
  {Ω : ℕ → Type*} [inst : DifferentialFormSpace Ω VF]
  {S₀ S₁ : SymplecticManifold Ω VF}
  {t : ℝ} :
-- imply
  inst.d ((1 - t) • S₀.ω + t • S₁.ω) = 0 :=
-- proof
  compatible_forms_convex_closed (S₀ := S₀) (S₁ := S₁) (t := t)

/--
[compatible_forms_convex_compat](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/AlmostComplexManifolds.lean)
-/
@[path]
private lemma compatible_forms_convex_compat_path
  {Ω : ℕ → Type*} [inst : DifferentialFormSpace Ω VF]
  {S₀ S₁ : SymplecticManifold Ω VF}
  {t : ℝ}
-- given
  (J : AlmostComplexStr (inst := inst))
  (h₀ : IsCompatibleACS S₀ J)
  (h₁ : IsCompatibleACS S₁ J) :
-- imply
  ∀ u v : VF, inst.ι (J.J u) (inst.ι (J.J v) ((1 - t) • S₀.ω + t • S₁.ω)) = inst.ι u (inst.ι v ((1 - t) • S₀.ω + t • S₁.ω)) :=
-- proof
  compatible_forms_convex_compat (S₀ := S₀) (S₁ := S₁) (t := t) J h₀ h₁

/--
[ι_neg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/AlmostComplexManifolds.lean)
-/
@[path]
private lemma ι_neg_path
  {Ω : ℕ → Type*} [inst : DifferentialFormSpace Ω VF]
  {p : ℕ}
-- given
  (X : VF) (α : Ω (p + 1)) :
-- imply
  inst.ι X (-α) = -inst.ι X α :=
-- proof
  ι_neg X α

/--
[ι_sub](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/AlmostComplexManifolds.lean)
-/
@[path]
private lemma ι_sub_path
  {Ω : ℕ → Type*} [inst : DifferentialFormSpace Ω VF]
  {p : ℕ}
-- given
  (X : VF) (α β : Ω (p + 1)) :
-- imply
  inst.ι X (α - β) = inst.ι X α - inst.ι X β :=
-- proof
  ι_sub X α β

/--
[compatible_forms_convex_nondeg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/AlmostComplexManifolds.lean)
-/
@[path]
private lemma compatible_forms_convex_nondeg_path
  {Ω : ℕ → Type*} [inst : DifferentialFormSpace Ω VF] [HasPositivity (Ω 0)]
  {S₀ S₁ : SymplecticManifold Ω VF}
  {t : ℝ}
-- given
  (J : AlmostComplexStr (inst := inst))
  (h_t₀ : IsTaming S₀ J)
  (h_t₁ : IsTaming S₁ J)
  (h_t : t ∈ Set.Icc 0 1) :
-- imply
  Function.Injective (fun X : VF => inst.ι X ((1 - t) • S₀.ω + t • S₁.ω)) :=
-- proof
  compatible_forms_convex_nondeg (S₀ := S₀) (S₁ := S₁) (t := t) J h_t₀ h_t₁ h_t

/--
[compatible_forms_convex_taming](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/AlmostComplexManifolds.lean)
-/
@[path]
private lemma compatible_forms_convex_taming_path
  {Ω : ℕ → Type*} [inst : DifferentialFormSpace Ω VF] [HasPositivity (Ω 0)]
  {S₀ S₁ : SymplecticManifold Ω VF}
  {t : ℝ}
-- given
  (J : AlmostComplexStr (inst := inst))
  (h_t₀ : IsTaming S₀ J)
  (h_t₁ : IsTaming S₁ J)
  (h_t : t ∈ Set.Icc 0 1) :
-- imply
  IsTaming (⟨(1 - t) • S₀.ω + t • S₁.ω, compatible_forms_convex_closed (S₀ := S₀) (S₁ := S₁) (t := t), compatible_forms_convex_nondeg (S₀ := S₀) (S₁ := S₁) (t := t) J h_t₀ h_t₁ h_t⟩ : SymplecticManifold Ω VF) J :=
-- proof
  compatible_forms_convex_taming (S₀ := S₀) (S₁ := S₁) (t := t) J h_t₀ h_t₁ h_t

/--
[DFSMorphism.pullback_zero'](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/AlmostComplexManifolds.lean)
-/
@[path]
private lemma pullback_zero_path
  {Ω_M Ω_X : ℕ → Type*} [DifferentialFormSpace Ω_M VF_M] [DifferentialFormSpace Ω_X VF_X]
  {i : DFSMorphism Ω_X VF_X Ω_M VF_M}
  {p : ℕ} :
-- imply
  i.pullback (0 : Ω_M p) = 0 :=
-- proof
  DFSMorphism.pullback_zero' (Ω_M := Ω_M) (Ω_X := Ω_X) (i := i) (p := p)

/--
[DFSMorphism.pullback_closed'](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/AlmostComplexManifolds.lean)
-/
@[path]
private lemma pullback_closed_path
  {Ω_M Ω_X : ℕ → Type*} [inst_M : DifferentialFormSpace Ω_M VF_M] [inst_X : DifferentialFormSpace Ω_X VF_X]
  {i : DFSMorphism Ω_X VF_X Ω_M VF_M}
  {p : ℕ}
  {α : Ω_M p}
-- given
  (h_closed : inst_M.d α = 0) :
-- imply
  inst_X.d (i.pullback α) = 0 :=
-- proof
  DFSMorphism.pullback_closed' (Ω_M := Ω_M) (Ω_X := Ω_X) (i := i) (p := p) (α := α) h_closed

/--
[DFSMorphism.pullback_sub'](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/AlmostComplexManifolds.lean)
-/
@[path]
private lemma pullback_sub_path
  {Ω_M Ω_X : ℕ → Type*} [DifferentialFormSpace Ω_M VF_M] [DifferentialFormSpace Ω_X VF_X]
  {i : DFSMorphism Ω_X VF_X Ω_M VF_M}
  {p : ℕ}
  {α β : Ω_M p} :
-- imply
  i.pullback (α - β) = i.pullback α - i.pullback β :=
-- proof
  DFSMorphism.pullback_sub' (Ω_M := Ω_M) (Ω_X := Ω_X) (i := i) (p := p) (α := α) (β := β)

/--
[acs_submanifold_symplectic](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/AlmostComplexManifolds.lean)
-/
@[path]
private lemma acs_submanifold_symplectic_path
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H}
  {ω : PointwiseSymplecticForm I M}
  {J : AlmostComplexStructure I M}
  {x : M}
  {W : Submodule ℝ (TangentSpace I x)}
-- given
  (h_compat : IsCompatibleACS_Mathlib I M ω J)
  (h_J_inv : ∀ v ∈ W, (J.J x) v ∈ W) :
-- imply
  ∀ v ∈ W, v ≠ 0 → ∃ w ∈ W, ω.form x v w ≠ 0 :=
-- proof
  acs_submanifold_symplectic (ω := ω) (J := J) (x := x) (W := W) h_compat h_J_inv

/--
[compRight_injective_of_symplectic](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/AlmostComplexManifolds.lean)
-/
@[path]
private lemma compRight_injective_of_symplectic_eq_path
  [AddCommGroup V]
  [Module ℝ V]
  {ω : LinearMap.BilinForm ℝ V}
  {J₁ J₂ : V →ₗ[ℝ] V}
-- given
  (h_ω : IsSymplecticForm ω)
  (h : ω.compRight J₁ = ω.compRight J₂) :
-- imply
  J₁ = J₂ :=
-- proof
  compRight_injective_of_symplectic_eq (ω := ω) (J₁ := J₁) (J₂ := J₂) h_ω h

/--
[polar_decomposition_compatible_J](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/AlmostComplexManifolds.lean)
-/
@[path]
private lemma polar_decomposition_compatible_J_eq_path
  [AddCommGroup V]
  [Module ℝ V]
  [FiniteDimensional ℝ V]
  {ω : LinearMap.BilinForm ℝ V}
-- given
  (h_ω : IsSymplecticForm ω) :
-- imply
  ∃ polar : LinearMap.BilinForm ℝ V → V →ₗ[ℝ] V, (∀ g, IsCompatibleComplexStr ω (polar g)) ∧ (∀ J : V →ₗ[ℝ] V, IsCompatibleComplexStr ω J → polar (ω.compRight J) = J) :=
-- proof
  polar_decomposition_compatible_J_eq (ω := ω) h_ω

/--
[pointwise_form_is_symplectic](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/AlmostComplexManifolds.lean)
-/
@[path]
private lemma pointwise_form_is_symplectic_eq_path
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H}
  {ω : PointwiseSymplecticForm I M}
  {x : M} :
-- imply
  IsSymplecticForm (ω.form x) :=
-- proof
  pointwise_form_is_symplectic_eq (ω := ω) (x := x)


-- created on 2026-10-23
-- updated on 2026-12-27
