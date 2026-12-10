module
import Mathlib
import Initialize.Tactic.Attr.Basic
import Def.v1.Atlas.AlgebraicGeometryI.code.QCohProjective.Part2
open MvPolynomial QCohProjective


/--
[twist_twist](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/QCohProjective.lean)
-/
@[path]
private lemma main
  [Field k]
  {n : ℕ}
  {M : GradedModuleData k n}
  {d₁ d₂ i : ℤ} :
-- imply
  ((M.twist d₁).twist d₂).component i = M.component (i + d₂ + d₁) := by
-- proof
  rfl

/--
[twist_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/QCohProjective.lean)
-/
@[path]
private lemma twist_zero
  [Field k]
  {n : ℕ}
  {M : GradedModuleData k n}
  {i : ℤ} :
-- imply
  (M.twist 0).component i = M.component i := by
-- proof
  simp [GradedModuleData.twist]

/--
[twist_neg_cancel](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/QCohProjective.lean)
-/
@[path]
private lemma twist_neg_cancel
  [Field k]
  {n : ℕ}
  {M : GradedModuleData k n}
  {d i : ℤ} :
-- imply
  ((M.twist d).twist (-d)).component i = M.component i := by
-- proof
  simp [GradedModuleData.twist, add_assoc]

/--
[twist_add](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/QCohProjective.lean)
-/
@[path]
private lemma twist_add
  [Field k]
  {n : ℕ}
  {M : GradedModuleData k n}
  {d₁ d₂ i : ℤ} :
-- imply
  ((M.twist d₁).twist d₂).component i = (M.twist (d₁ + d₂)).component i := by
-- proof
  simp [GradedModuleData.twist, add_assoc, add_comm d₂ d₁]

/--
[torsion_iff_killed](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/QCohProjective.lean)
-/
@[path]
private lemma torsion_iff_killed
  [CommRing A]
  [IsDomain A]
  [AddCommGroup M]
  [Module A M]
  {m : M} :
-- imply
  m ∈ Submodule.torsion A M ↔ ∃ r : A, r ≠ 0 ∧ r • m = 0 := by
-- proof
  rw [Submodule.mem_torsion_iff]
  constructor
  ·
    rintro ⟨⟨a, ha⟩, ham⟩
    exact ⟨a, mem_nonZeroDivisors_iff_ne_zero.mp ha, ham⟩
  ·
    rintro ⟨r, hr, hrm⟩
    exact ⟨⟨r, mem_nonZeroDivisors_iff_ne_zero.mpr hr⟩, hrm⟩

/--
[torsion_module_iff_all_torsion](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/QCohProjective.lean)
-/
@[path]
private lemma torsion_module_iff_all_torsion
  [CommRing A]
  [IsDomain A]
  [AddCommGroup M]
  [Module A M] :
-- imply
  (∀ m : M, m ∈ Submodule.torsion A M) ↔ ∀ m : M, ∃ r : A, r ≠ 0 ∧ r • m = 0 := by
-- proof
  constructor
  ·
    intro h m
    have hm := h m
    rw [Submodule.mem_torsion_iff] at hm
    obtain ⟨⟨a, ha⟩, ham⟩ := hm
    exact ⟨a, mem_nonZeroDivisors_iff_ne_zero.mp ha, ham⟩
  ·
    intro h m
    rw [Submodule.mem_torsion_iff]
    obtain ⟨r, hr, hrm⟩ := h m
    exact ⟨⟨r, mem_nonZeroDivisors_iff_ne_zero.mpr hr⟩, hrm⟩

/--
[torsion_submodule_eq_set](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/QCohProjective.lean)
-/
@[path]
private lemma torsion_submodule_eq_set
  [CommRing A]
  [IsDomain A]
  [AddCommGroup M]
  [Module A M] :
-- imply
  (Submodule.torsion A M : Set M) = {m : M | ∃ r : A, r ≠ 0 ∧ r • m = 0} := by
-- proof
  ext m
  exact torsion_iff_killed (A := A) (M := M) (m := m)

/--
[serre_quotient_iso_criterion](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/QCohProjective.lean)
-/
@[path]
private lemma serre_quotient_iso_criterion
  [CommRing A]
  [IsDomain A]
  [AddCommGroup M]
  [Module A M]
  [AddCommGroup N]
  [Module A N]
  {f : M →ₗ[A] N} :
-- imply
  (∀ m : M, f m = 0 → m ∈ Submodule.torsion A M) ∧ (∀ n : N, ∃ r : A, r ≠ 0 ∧ r • n ∈ LinearMap.range f) → (∀ m : M, f m ∈ Submodule.torsion A N → m ∈ Submodule.torsion A M) ∧ (∀ n : N, n ∈ Submodule.torsion A N ∨ ∃ r : A, r ≠ 0 ∧ r • n ∈ LinearMap.range f) := by
-- proof
  intro ⟨h_ker, h_coker⟩
  constructor
  ·
    intro m hfm
    rw [torsion_iff_killed] at hfm ⊢
    obtain ⟨r, hr, hrfm⟩ := hfm
    have hfr : f (r • m) = 0 := by rw [map_smul, hrfm]
    have hrm_tors := h_ker _ hfr
    rw [torsion_iff_killed] at hrm_tors
    obtain ⟨s, hs, hsrm⟩ := hrm_tors
    refine ⟨s * r, mul_ne_zero hs hr, ?_⟩
    rw [mul_smul, hsrm]
  ·
    intro n
    obtain ⟨r, hr, hrn⟩ := h_coker n
    exact Or.inr ⟨r, hr, hrn⟩

/--
[tilde_proj_exact](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/QCohProjective.lean)
-/
@[path]
private lemma tilde_proj_exact
  [CommRing A]
  [AddCommGroup M₁]
  [Module A M₁]
  [AddCommGroup M₂]
  [Module A M₂]
  [AddCommGroup M₃]
  [Module A M₃]
  {f : M₁ →ₗ[A] M₂}
  {g : M₂ →ₗ[A] M₃}
  {S : Submonoid A}
-- given
  (hex : Function.Exact f g) :
-- imply
  Function.Exact (LocalizedModule.map S f) (LocalizedModule.map S g) :=
-- proof
  LocalizedModule.map_exact S f g hex

/--
[shiftedModule_degree_zero_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/QCohProjective.lean)
-/
@[path]
private lemma shiftedModule_degree_zero_eq
  [Field k]
  {n : ℕ}
  {M : GradedModuleData k n}
  {d : ℤ} :
-- imply
  (M.twist d).component 0 = M.component d := by
-- proof
  simp [GradedModuleData.twist]

/--
[globalSections_Od_finrank](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/QCohProjective.lean)
-/
@[path]
private lemma globalSections_Od_finrank
  [Field k]
  {n d : ℕ} :
-- imply
  Module.finrank k (homogeneousSubmodule (Fin (n + 1)) k d) = (n + d).choose n := by
-- proof
  rw [_root_.homogeneousSubmodule_finrank]
  have h1 : n + 1 + d - 1 = n + d := by omega
  rw [h1, Nat.choose_symm_add.symm]

/--
[homogeneous_component_finiteDim](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/QCohProjective.lean)
-/
@[path]
private lemma homogeneous_component_finiteDim
  [Field k]
  {n d : ℕ} :
-- imply
  Module.Finite k (homogeneousSubmodule (Fin n) k d) :=
-- proof
  _root_.homogeneousSubmodule_finiteDimensional (k := k) (n := n) (d := d)

/--
[surjective_mapQ](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/QCohProjective.lean)
-/
@[path]
private lemma surjective_mapQ
  [CommRing A]
  [AddCommGroup M]
  [Module A M]
  [AddCommGroup N]
  [Module A N]
  {f : M →ₗ[A] N}
  {p : Submodule A M}
  {q : Submodule A N}
-- given
  (hf : Function.Surjective f)
  (hpq : p ≤ q.comap f) :
-- imply
  Function.Surjective (p.mapQ q f hpq) := by
-- proof
  intro y
  obtain ⟨n, rfl⟩ := Submodule.Quotient.mk_surjective q y
  obtain ⟨m, rfl⟩ := hf n
  exact ⟨Submodule.Quotient.mk m, rfl⟩

/--
[localization_preserves_surjectivity](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/QCohProjective.lean)
-/
@[path]
private lemma localization_preserves_surjectivity
  [CommRing A]
  [AddCommGroup M]
  [Module A M]
  [AddCommGroup N]
  [Module A N]
  [AddCommGroup P]
  [Module A P]
  {f : M →ₗ[A] N}
  {g : N →ₗ[A] P}
-- given
  (hf : Function.Surjective f)
  (hg : Function.Surjective g) :
-- imply
  Function.Surjective (g.comp f) :=
-- proof
  hg.comp hf

/--
[fg_module_quotient_of_free](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/QCohProjective.lean)
-/
@[path]
private lemma fg_module_quotient_of_free
  [CommRing A]
  [AddCommGroup M]
  [Module A M]
  [Module.Finite A M] :
-- imply
  ∃ (n : ℕ) (f : (Fin n → A) →ₗ[A] M), Function.Surjective f := by
-- proof
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := A) (M := M)
  refine ⟨n, (Finsupp.linearCombination A s).comp
    (Finsupp.linearEquivFunOnFinite A A (Fin n)).symm.toLinearMap, ?_⟩
  intro m
  have hm : m ∈ Submodule.span A (Set.range s) := hs ▸ Submodule.mem_top
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hm
  obtain ⟨c, rfl⟩ := hm
  refine ⟨Finsupp.linearEquivFunOnFinite A A (Fin n) c, ?_⟩
  simp [LinearMap.comp_apply, LinearEquiv.symm_apply_apply,
    Finsupp.linearCombination_apply]

/--
[torsion_killed_by_localization](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/QCohProjective.lean)
-/
@[path]
private lemma torsion_killed_by_localization
  [CommRing A]
  [IsDomain A]
  [AddCommGroup M]
  [Module A M]
  {S : Submonoid A}
  {m : M}
-- given
  (hm : m ∈ Submodule.torsion A M)
  (hS : nonZeroDivisors A ≤ S) :
-- imply
  ∃ t : S, (t : A) • m = 0 := by
-- proof
  rw [Submodule.mem_torsion_iff] at hm
  obtain ⟨⟨a, ha⟩, ham⟩ := hm
  exact ⟨⟨a, hS ha⟩, ham⟩

/--
[torsion_module_localization_trivial](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/QCohProjective.lean)
-/
@[path]
private lemma torsion_module_localization_trivial
  [CommRing A]
  [IsDomain A]
  [AddCommGroup M]
  [Module A M]
  {m : M}
-- given
  (htors : ∀ m : M, m ∈ Submodule.torsion A M) :
-- imply
  ∃ r : A, r ≠ 0 ∧ r • m = 0 :=
-- proof
  (torsion_module_iff_all_torsion.mp htors) m

/--
[double_twist_eq_twist_add](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/QCohProjective.lean)
-/
@[path]
private lemma double_twist_eq_twist_add
  [Field k]
  {n : ℕ}
  {M : GradedModuleData k n}
  {d₁ d₂ i : ℤ} :
-- imply
  ((M.twist d₁).twist d₂).component i = (M.twist (d₁ + d₂)).component i := by
-- proof
  simp [GradedModuleData.twist, add_assoc, add_comm d₂ d₁]

/--
[twist_tensor_product_correspondence](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/QCohProjective.lean)
-/
@[path]
private lemma twist_tensor_product_correspondence
  [Field k]
  {n : ℕ}
  {M : GradedModuleData k n}
  {d₁ d₂ i : ℤ} :
-- imply
  ((M.twist d₁).twist d₂).component i = (M.twist (d₁ + d₂)).component i :=
-- proof
  double_twist_eq_twist_add (M := M) (d₁ := d₁) (d₂ := d₂) (i := i)

/--
[twist_zero_structure_sheaf](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/QCohProjective.lean)
-/
@[path]
private lemma twist_zero_structure_sheaf
  [Field k]
  {n : ℕ}
  {M : GradedModuleData k n}
  {i : ℤ} :
-- imply
  (M.twist 0).component i = M.component i := by
-- proof
  simp [GradedModuleData.twist]

/--
[globalSections_twisted_structure_sheaf](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/QCohProjective.lean)
-/
@[path]
private lemma globalSections_twisted_structure_sheaf
  [Field k]
  {n : ℕ}
  {M : GradedModuleData k n}
  {d : ℤ} :
-- imply
  (M.twist d).component 0 = M.component d := by
-- proof
  simp [GradedModuleData.twist]

/--
[globalSections_Od_dimension](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/QCohProjective.lean)
-/
@[path]
private lemma globalSections_Od_dimension
  [Field k]
  {n d : ℕ} :
-- imply
  Module.finrank k (gradedComponent k n d) = (n + d).choose n := by
-- proof
  unfold gradedComponent
  exact globalSections_Od_finrank (k := k) (n := n) (d := d)

/--
[hilbert_function_via_Od](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/QCohProjective.lean)
-/
@[path]
private lemma hilbert_function_via_Od
  [Field k]
  {n d : ℕ} :
-- imply
  Module.finrank k (gradedComponent k n d) = (n + d).choose d := by
-- proof
  rw [globalSections_Od_dimension]
  exact Nat.choose_symm_of_eq_add (by omega)

/--
[gradedComponent_mono](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/QCohProjective.lean)
-/
@[path]
private lemma gradedComponent_mono
  [Field k]
  {n d : ℕ} :
-- imply
  Module.finrank k (gradedComponent k n d) ≤ Module.finrank k (gradedComponent k n (d + 1)) := by
-- proof
  simp only [globalSections_Od_dimension]
  exact Nat.choose_le_choose n (by omega)


-- created on 2026-10-23
