module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.NumberTheoryI.code.DirichletUnits
open NumberField NumberField.Units NumberField.InfinitePlace NumberField.Units.dirichletUnitTheorem Module NumberField.mixedEmbedding
open scoped NumberField Classical Polynomial nonZeroDivisors NNReal
open NumberField.Units.dirichletUnitTheorem Module
open NumberField.mixedEmbedding
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[logEmbedding_ker_eq_torsion](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
@[path]
private lemma main
  {K : Type*}
  [Field K]
  [NumberField K] :
-- imply
  (NumberField.Units.logEmbedding K).ker = (torsion K).toAddSubgroup :=
-- proof
  logEmbedding_ker


/--
[logEmbedding_ker_eq_torsion](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
public abbrev logEmbedding_ker_eq_torsion := @_root_.main

/--
[def_15_3_size_hom](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
@[path]
private lemma def_15_3_size_hom_path
  {K : Type*}
  [Field K]
  [NumberField K]
  {I₁ I₂ : FractionalIdeal (nonZeroDivisors (𝓞 K)) K}
  {f₁ f₂ : InfinitePlace K → ℝ} :
-- imply
  def_15_3_size K (I₁ * I₂) (f₁ * f₂) = def_15_3_size K I₁ f₁ * def_15_3_size K I₂ f₂ := by
-- proof
  simp only [def_15_3_size, Pi.mul_apply, mul_pow, Finset.prod_mul_distrib, map_mul, Rat.cast_mul]
  ring


/--
[def_15_3_size_hom](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
public abbrev def_15_3_size_hom := @_root_.def_15_3_size_hom_path

/--
[def_15_3_kernel_contains_princ](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
@[path]
private lemma def_15_3_kernel_contains_princ_path
  {K : Type*}
  [Field K]
  [NumberField K]
  {x : K}
-- given
  (hx : x ≠ 0) :
-- imply
  def_15_3_size K (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) x) (fun w => w x) = 1 := by
-- proof
  simp only [def_15_3_size]
  rw [InfinitePlace.prod_eq_abs_norm, FractionalIdeal.absNorm_span_singleton]
  exact div_self (Rat.cast_ne_zero.mpr (abs_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hx)))


/--
[def_15_3_kernel_contains_princ](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
public abbrev def_15_3_kernel_contains_princ := @_root_.def_15_3_kernel_contains_princ_path

/--
[def_15_3_L_subset_I_c](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
@[path]
private lemma def_15_3_L_subset_I_c_path
  {K : Type*}
  [Field K]
  [NumberField K]
  {I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K}
  {f : InfinitePlace K → ℝ} :
-- imply
  def_15_3_L K I f ⊆ (I : Set K) :=
-- proof
  fun _ hx => hx.1


/--
[def_15_3_L_subset_I_c](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
public abbrev def_15_3_L_subset_I_c := @_root_.def_15_3_L_subset_I_c_path

/--
[lem_15_7_unitLattice_spans_top](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
@[path]
private lemma lem_15_7_unitLattice_spans_top_path
  {K : Type*}
  [Field K]
  [NumberField K] :
-- imply
  Submodule.span ℝ (unitLattice K : Set (logSpace K)) = ⊤ :=
-- proof
  unitLattice_span_eq_top K


/--
[lem_15_7_unitLattice_spans_top](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
public abbrev lem_15_7_unitLattice_spans_top := @_root_.lem_15_7_unitLattice_spans_top_path

/--
[lem_15_7_unitLattice_discrete](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
@[path]
private lemma lem_15_7_unitLattice_discrete_path
  {K : Type*}
  [Field K]
  [NumberField K] :
-- imply
  DiscreteTopology (unitLattice K) :=
-- proof
  inferInstance


/--
[lem_15_7_unitLattice_discrete](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
public abbrev lem_15_7_unitLattice_discrete := @_root_.lem_15_7_unitLattice_discrete_path

/--
[lem_15_7_unitLattice_inter_ball_finite](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
@[path]
private lemma lem_15_7_unitLattice_inter_ball_finite_path
  {K : Type*}
  [Field K]
  [NumberField K]
  {r : ℝ} :
-- imply
  ((unitLattice K : Set (logSpace K)) ∩ Metric.closedBall 0 r).Finite :=
-- proof
  unitLattice_inter_ball_finite K r


/--
[lem_15_7_unitLattice_inter_ball_finite](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
public abbrev lem_15_7_unitLattice_inter_ball_finite := @_root_.lem_15_7_unitLattice_inter_ball_finite_path

/--
[def_15_3_L_eq_arakelovL](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
@[path]
private lemma def_15_3_L_eq_arakelovL_path
  {K : Type*}
  [Field K]
  [NumberField K]
  {I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K}
  {f : InfinitePlace K → ℝ} :
-- imply
  def_15_3_L K I f = arakelovL K I f :=
-- proof
  rfl


/--
[def_15_3_L_eq_arakelovL](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
public abbrev def_15_3_L_eq_arakelovL := @_root_.def_15_3_L_eq_arakelovL_path

/--
[lem_15_7_arakelov_L_finite](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
@[path]
private lemma lem_15_7_arakelov_L_finite_path
  {K : Type*}
  [Field K]
  [NumberField K]
  {I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K}
  {f : InfinitePlace K → ℝ} :
-- imply
  Set.Finite (arakelovL K I f) := by
-- proof
  obtain ⟨a, ha_mem, ha_int⟩ := I.isFractional
  have ha_ne : (a : K) ≠ 0 := by
    intro h; apply nonZeroDivisors.ne_zero ha_mem; exact Subtype.val_injective h
  let B := Finset.univ.sup' Finset.univ_nonempty (fun w : InfinitePlace K => w (a : K) * f w)
  apply Set.Finite.of_injOn (f := fun x => (a : K) * x)
    (t := {y : K | IsIntegral ℤ y ∧ ∀ φ : K →+* ℂ, ‖φ y‖ ≤ B})
  · intro x hx
    simp only [Set.mem_ofPred_eq, arakelovL] at hx ⊢
    constructor
    · have h := ha_int x hx.1
      obtain ⟨c, hc⟩ := h
      rw [Algebra.smul_def] at hc
      exact hc.symm ▸ c.property
    · intro φ
      rw [map_mul, norm_mul]
      calc ‖φ (a : K)‖ * ‖φ x‖
        = (InfinitePlace.mk φ) (a : K) * ‖φ x‖ := by rw [← InfinitePlace.apply φ]
        _ = (InfinitePlace.mk φ) (a : K) * (InfinitePlace.mk φ) x := by
            rw [← InfinitePlace.apply φ x]
        _ ≤ (InfinitePlace.mk φ) (a : K) * f (InfinitePlace.mk φ) := by
            gcongr; exact hx.2 _
        _ ≤ B := Finset.le_sup'_of_le _ (Finset.mem_univ _) le_rfl
  · intro x _ y _ h
    exact mul_left_cancel₀ ha_ne h
  · exact Embeddings.finite_of_norm_le K ℂ B


/--
[lem_15_7_arakelov_L_finite](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
public abbrev lem_15_7_arakelov_L_finite := @_root_.lem_15_7_arakelov_L_finite_path

/--
[cor_15_8_torsion_finite](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
@[path]
private lemma cor_15_8_torsion_finite_path
  {K : Type*}
  [Field K]
  [NumberField K] :
-- imply
  Finite (torsion K) :=
-- proof
  inferInstance


/--
[cor_15_8_torsion_finite](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
public abbrev cor_15_8_torsion_finite := @_root_.cor_15_8_torsion_finite_path

/--
[cor_15_8_kernel_characterization](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
@[path]
private lemma cor_15_8_kernel_characterization_path
  {K : Type*}
  [Field K]
  [NumberField K]
  {x : (𝓞 K)ˣ} :
-- imply
  x ∈ torsion K ↔ ∀ w : InfinitePlace K, w x = 1 :=
-- proof
  mem_torsion K


/--
[cor_15_8_kernel_characterization](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
public abbrev cor_15_8_kernel_characterization := @_root_.cor_15_8_kernel_characterization_path

/--
[cor_15_8_logEmbedding_eq_zero_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
@[path]
private lemma cor_15_8_logEmbedding_eq_zero_iff_path
  {K : Type*}
  [Field K]
  [NumberField K]
  {x : (𝓞 K)ˣ} :
-- imply
  logEmbedding K (Additive.ofMul x) = 0 ↔ x ∈ torsion K :=
-- proof
  logEmbedding_eq_zero_iff


/--
[cor_15_8_logEmbedding_eq_zero_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
public abbrev cor_15_8_logEmbedding_eq_zero_iff := @_root_.cor_15_8_logEmbedding_eq_zero_iff_path

/--
[cor_15_8_torsion_subgroup](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
@[path]
private lemma cor_15_8_torsion_subgroup_path
  {K : Type*}
  [Field K]
  [NumberField K] :
-- imply
  torsion K = CommGroup.torsion (𝓞 K)ˣ :=
-- proof
  rfl


/--
[cor_15_8_torsion_subgroup](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
public abbrev cor_15_8_torsion_subgroup := @_root_.cor_15_8_torsion_subgroup_path

/--
[cor_15_8_torsion_cyclic](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
@[path]
private lemma cor_15_8_torsion_cyclic_path
  {K : Type*}
  [Field K]
  [NumberField K] :
-- imply
  IsCyclic (torsion K) :=
-- proof
  inferInstance


/--
[cor_15_8_torsion_cyclic](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
public abbrev cor_15_8_torsion_cyclic := @_root_.cor_15_8_torsion_cyclic_path

/--
[prop_15_9_unit_rank](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
@[path]
private lemma prop_15_9_unit_rank_path
  {K : Type*}
  [Field K]
  [NumberField K] :
-- imply
  finrank ℤ (↥(unitLattice K)) = rank K :=
-- proof
  unitLattice_rank K


/--
[prop_15_9_unit_rank](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
public abbrev prop_15_9_unit_rank := @_root_.prop_15_9_unit_rank_path

/--
[rank_eq_card_sub_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
@[path]
private lemma rank_eq_card_sub_one_path
  {K : Type*}
  [Field K]
  [NumberField K] :
-- imply
  rank K = Fintype.card (InfinitePlace K) - 1 :=
-- proof
  rfl


/--
[rank_eq_card_sub_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
public abbrev rank_eq_card_sub_one := @_root_.rank_eq_card_sub_one_path

/--
[prop_15_9_L_contains_nonzero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
@[path]
private lemma prop_15_9_L_contains_nonzero_path
  {K : Type*}
  [Field K]
  [NumberField K]
  {I : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
  {f : InfinitePlace K → NNReal}
-- given
  (h : minkowskiBound K I < MeasureTheory.volume (convexBodyLT K f)) :
-- imply
  ∃ a ∈ arakelovL K (I : FractionalIdeal (𝓞 K)⁰ K) (fun w => (f w : ℝ)), a ≠ 0 := by
-- proof
  obtain ⟨a, ha_mem, ha_ne, ha_bd⟩ := exists_ne_zero_mem_ideal_lt K I h
  exact ⟨a, ⟨ha_mem, fun w => le_of_lt (ha_bd w)⟩, ha_ne⟩


/--
[prop_15_9_L_contains_nonzero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
public abbrev prop_15_9_L_contains_nonzero := @_root_.prop_15_9_L_contains_nonzero_path

/--
[prop_15_11_fundSystem_lattice_basis](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
@[path]
private lemma prop_15_11_fundSystem_lattice_basis_path
  {K : Type*}
  [Field K]
  [NumberField K]
  {i : Fin (rank K)} :
-- imply
  (logEmbedding K) (Additive.ofMul (fundSystem K i)) = ↑((basisUnitLattice K) i) :=
-- proof
  logEmbedding_fundSystem K i


/--
[prop_15_11_fundSystem_lattice_basis](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
public abbrev prop_15_11_fundSystem_lattice_basis := @_root_.prop_15_11_fundSystem_lattice_basis_path

/--
[prop_15_11_closure_fundSystem_sup_torsion_eq_top](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
@[path]
private lemma prop_15_11_closure_fundSystem_sup_torsion_eq_top_path
  {K : Type*}
  [Field K]
  [NumberField K] :
-- imply
  Subgroup.closure (Set.range (fundSystem K)) ⊔ torsion K = ⊤ :=
-- proof
  closure_fundSystem_sup_torsion_eq_top K


/--
[prop_15_11_closure_fundSystem_sup_torsion_eq_top](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
public abbrev prop_15_11_closure_fundSystem_sup_torsion_eq_top := @_root_.prop_15_11_closure_fundSystem_sup_torsion_eq_top_path

/--
[thm_15_12_dirichlet_unit_theorem](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
@[path]
private lemma thm_15_12_dirichlet_unit_theorem_path
  {K : Type*}
  [Field K]
  [NumberField K]
  {x : (𝓞 K)ˣ} :
-- imply
  ∃! ζe : torsion K × (Fin (rank K) → ℤ), x = ζe.1 * ∏ i, (fundSystem K i) ^ (ζe.2 i) :=
-- proof
  exist_unique_eq_mul_prod K x


/--
[thm_15_12_dirichlet_unit_theorem](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
public abbrev thm_15_12_dirichlet_unit_theorem := @_root_.thm_15_12_dirichlet_unit_theorem_path

/--
[thm_15_12_units_fg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
@[path]
private lemma thm_15_12_units_fg_path
  {K : Type*}
  [Field K]
  [NumberField K] :
-- imply
  Monoid.FG (𝓞 K)ˣ :=
-- proof
  inferInstance


/--
[thm_15_12_units_fg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
public abbrev thm_15_12_units_fg := @_root_.thm_15_12_units_fg_path

/--
[thm_15_13_number_field_case](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
@[path]
private lemma thm_15_13_number_field_case_path
  {K : Type*}
  [Field K]
  [NumberField K]
  {x : (𝓞 K)ˣ} :
-- imply
  ∃! ζe : torsion K × (Fin (rank K) → ℤ), x = ζe.1 * ∏ i, (fundSystem K i) ^ (ζe.2 i) :=
-- proof
  thm_15_12_dirichlet_unit_theorem_path


/--
[thm_15_13_number_field_case](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
public abbrev thm_15_13_number_field_case := @_root_.thm_15_13_number_field_case_path

/--
[def_15_16_regulator_pos](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
@[path]
private lemma def_15_16_regulator_pos_path
  {K : Type*}
  [Field K]
  [NumberField K] :
-- imply
  0 < regulator K :=
-- proof
  regulator_pos K


/--
[def_15_16_regulator_pos](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
public abbrev def_15_16_regulator_pos := @_root_.def_15_16_regulator_pos_path

/--
[def_15_16_regulator_ne_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
@[path]
private lemma def_15_16_regulator_ne_zero_path
  {K : Type*}
  [Field K]
  [NumberField K] :
-- imply
  regulator K ≠ 0 :=
-- proof
  regulator_ne_zero K


/--
[def_15_16_regulator_ne_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
public abbrev def_15_16_regulator_ne_zero := @_root_.def_15_16_regulator_ne_zero_path

/--
[def_15_16_regulator_eq_det](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
@[path]
private lemma def_15_16_regulator_eq_det_path
  {K : Type*}
  [Field K]
  [NumberField K]
  {w' : InfinitePlace K}
-- given
  (e : {w // w ≠ w'} ≃ Fin (rank K)) :
-- imply
  regulator K =
    |(Matrix.of fun i w : {w // w ≠ w'} ↦ (mult w.val : ℝ) *
      Real.log (w.val (fundSystem K (e i) : K))).det| :=
-- proof
  regulator_eq_det K w' e


/--
[def_15_16_regulator_eq_det](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
public abbrev def_15_16_regulator_eq_det := @_root_.def_15_16_regulator_eq_det_path

/--
[arakelovDivisor_size_mul](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
@[path]
private lemma arakelovDivisor_size_mul_path
  {K : Type*}
  [Field K]
  [NumberField K]
  {I₁ I₂ : FractionalIdeal (nonZeroDivisors (𝓞 K)) K}
  {f₁ f₂ : InfinitePlace K → ℝ} :
-- imply
  def_15_3_size K (I₁ * I₂) (f₁ * f₂) = def_15_3_size K I₁ f₁ * def_15_3_size K I₂ f₂ :=
-- proof
  def_15_3_size_hom_path


/--
[arakelovDivisor_size_mul](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
public abbrev arakelovDivisor_size_mul := @_root_.arakelovDivisor_size_mul_path

/--
[arakelovDivisor_principal_size_eq_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
@[path]
private lemma arakelovDivisor_principal_size_eq_one_path
  {K : Type*}
  [Field K]
  [NumberField K]
  {x : K}
-- given
  (hx : x ≠ 0) :
-- imply
  def_15_3_size K (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) x) (fun w => w x) = 1 :=
-- proof
  def_15_3_kernel_contains_princ_path hx


/--
[arakelovDivisor_principal_size_eq_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
public abbrev arakelovDivisor_principal_size_eq_one := @_root_.arakelovDivisor_principal_size_eq_one_path

/--
[arakelovDivisor_L_subset](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
@[path]
private lemma arakelovDivisor_L_subset_path
  {K : Type*}
  [Field K]
  [NumberField K]
  {I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K}
  {f : InfinitePlace K → ℝ} :
-- imply
  def_15_3_L K I f ⊆ (I : Set K) :=
-- proof
  def_15_3_L_subset_I_c_path


/--
[arakelovDivisor_L_subset](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
public abbrev arakelovDivisor_L_subset := @_root_.arakelovDivisor_L_subset_path

/--
[unitLattice_spans_top](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
@[path]
private lemma unitLattice_spans_top_path
  {K : Type*}
  [Field K]
  [NumberField K] :
-- imply
  Submodule.span ℝ (unitLattice K : Set (logSpace K)) = ⊤ :=
-- proof
  lem_15_7_unitLattice_spans_top_path


/--
[unitLattice_spans_top](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
public abbrev unitLattice_spans_top := @_root_.unitLattice_spans_top_path

/--
[unitLattice_discreteTopology](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
@[path]
private lemma unitLattice_discreteTopology_path
  {K : Type*}
  [Field K]
  [NumberField K] :
-- imply
  DiscreteTopology (unitLattice K) :=
-- proof
  lem_15_7_unitLattice_discrete_path


/--
[unitLattice_discreteTopology](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
public abbrev unitLattice_discreteTopology := @_root_.unitLattice_discreteTopology_path

/--
[arakelovL_finite](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
@[path]
private lemma arakelovL_finite_path
  {K : Type*}
  [Field K]
  [NumberField K]
  {I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K}
  {f : InfinitePlace K → ℝ} :
-- imply
  Set.Finite (arakelovL K I f) :=
-- proof
  lem_15_7_arakelov_L_finite_path


/--
[arakelovL_finite](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
public abbrev arakelovL_finite := @_root_.arakelovL_finite_path

/--
[torsion_finite](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
@[path]
private lemma torsion_finite_path
  {K : Type*}
  [Field K]
  [NumberField K] :
-- imply
  Finite (torsion K) :=
-- proof
  cor_15_8_torsion_finite_path


/--
[torsion_finite](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
public abbrev torsion_finite := @_root_.torsion_finite_path

/--
[mem_torsion_iff_forall_infinitePlace_eq_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
@[path]
private lemma mem_torsion_iff_forall_infinitePlace_eq_one_path
  {K : Type*}
  [Field K]
  [NumberField K]
  {x : (𝓞 K)ˣ} :
-- imply
  x ∈ torsion K ↔ ∀ w : InfinitePlace K, w x = 1 :=
-- proof
  cor_15_8_kernel_characterization_path


/--
[mem_torsion_iff_forall_infinitePlace_eq_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
public abbrev mem_torsion_iff_forall_infinitePlace_eq_one := @_root_.mem_torsion_iff_forall_infinitePlace_eq_one_path

/--
[logEmbedding_eq_zero_iff_mem_torsion](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
@[path]
private lemma logEmbedding_eq_zero_iff_mem_torsion_path
  {K : Type*}
  [Field K]
  [NumberField K]
  {x : (𝓞 K)ˣ} :
-- imply
  logEmbedding K (Additive.ofMul x) = 0 ↔ x ∈ torsion K :=
-- proof
  cor_15_8_logEmbedding_eq_zero_iff_path


/--
[logEmbedding_eq_zero_iff_mem_torsion](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
public abbrev logEmbedding_eq_zero_iff_mem_torsion := @_root_.logEmbedding_eq_zero_iff_mem_torsion_path

/--
[torsion_eq_commGroup_torsion](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
@[path]
private lemma torsion_eq_commGroup_torsion_path
  {K : Type*}
  [Field K]
  [NumberField K] :
-- imply
  torsion K = CommGroup.torsion (𝓞 K)ˣ :=
-- proof
  cor_15_8_torsion_subgroup_path


/--
[torsion_eq_commGroup_torsion](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
public abbrev torsion_eq_commGroup_torsion := @_root_.torsion_eq_commGroup_torsion_path

/--
[torsion_isCyclic](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
@[path]
private lemma torsion_isCyclic_path
  {K : Type*}
  [Field K]
  [NumberField K] :
-- imply
  IsCyclic (torsion K) :=
-- proof
  cor_15_8_torsion_cyclic_path


/--
[torsion_isCyclic](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
public abbrev torsion_isCyclic := @_root_.torsion_isCyclic_path

/--
[rootsOfUnity_characterization](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
@[path]
private lemma rootsOfUnity_characterization_path
  {K : Type*}
  [Field K]
  [NumberField K] :
-- imply
  Finite (torsion K) ∧ IsCyclic (torsion K) ∧ (∀ x : (𝓞 K)ˣ, x ∈ torsion K ↔ ∀ w : InfinitePlace K, w x = 1) :=
-- proof
  ⟨cor_15_8_torsion_finite_path, cor_15_8_torsion_cyclic_path,
    fun x => cor_15_8_kernel_characterization_path (x := x)⟩


/--
[rootsOfUnity_characterization](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
public abbrev rootsOfUnity_characterization := @_root_.rootsOfUnity_characterization_path

/--
[unitLattice_finrank_eq_rank](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
@[path]
private lemma unitLattice_finrank_eq_rank_path
  {K : Type*}
  [Field K]
  [NumberField K] :
-- imply
  finrank ℤ (↑(unitLattice K)) = rank K :=
-- proof
  prop_15_9_unit_rank_path


/--
[unitLattice_finrank_eq_rank](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
public abbrev unitLattice_finrank_eq_rank := @_root_.unitLattice_finrank_eq_rank_path

/--
[arakelovL_exists_ne_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
@[path]
private lemma arakelovL_exists_ne_zero_path
  {K : Type*}
  [Field K]
  [NumberField K]
  {I : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
  {f : InfinitePlace K → NNReal}
-- given
  (h : minkowskiBound K I < MeasureTheory.volume (convexBodyLT K f)) :
-- imply
  ∃ a ∈ arakelovL K (I : FractionalIdeal (𝓞 K)⁰ K) (fun w => (f w : ℝ)), a ≠ 0 :=
-- proof
  prop_15_9_L_contains_nonzero_path h


/--
[arakelovL_exists_ne_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
public abbrev arakelovL_exists_ne_zero := @_root_.arakelovL_exists_ne_zero_path

/--
[logEmbedding_fundSystem_eq_basisUnitLattice](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
@[path]
private lemma logEmbedding_fundSystem_eq_basisUnitLattice_path
  {K : Type*}
  [Field K]
  [NumberField K]
  {i : Fin (rank K)} :
-- imply
  (logEmbedding K) (Additive.ofMul (fundSystem K i)) = ↑((basisUnitLattice K) i) :=
-- proof
  prop_15_11_fundSystem_lattice_basis_path


/--
[logEmbedding_fundSystem_eq_basisUnitLattice](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
public abbrev logEmbedding_fundSystem_eq_basisUnitLattice := @_root_.logEmbedding_fundSystem_eq_basisUnitLattice_path

/--
[closure_fundSystem_sup_torsion](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
@[path]
private lemma closure_fundSystem_sup_torsion_path
  {K : Type*}
  [Field K]
  [NumberField K] :
-- imply
  Subgroup.closure (Set.range (fundSystem K)) ⊔ torsion K = ⊤ :=
-- proof
  prop_15_11_closure_fundSystem_sup_torsion_eq_top_path


/--
[closure_fundSystem_sup_torsion](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
public abbrev closure_fundSystem_sup_torsion := @_root_.closure_fundSystem_sup_torsion_path

/--
[unit_eq_torsion_mul_fundSystem_pow](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
@[path]
private lemma unit_eq_torsion_mul_fundSystem_pow_path
  {K : Type*}
  [Field K]
  [NumberField K]
  {x : (𝓞 K)ˣ} :
-- imply
  ∃! ζe : torsion K × (Fin (rank K) → ℤ), x = ζe.1 * ∏ i, (fundSystem K i) ^ (ζe.2 i) :=
-- proof
  thm_15_12_dirichlet_unit_theorem_path


/--
[unit_eq_torsion_mul_fundSystem_pow](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
public abbrev unit_eq_torsion_mul_fundSystem_pow := @_root_.unit_eq_torsion_mul_fundSystem_pow_path

/--
[units_fg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
@[path]
private lemma units_fg_path
  {K : Type*}
  [Field K]
  [NumberField K] :
-- imply
  Monoid.FG (𝓞 K)ˣ :=
-- proof
  thm_15_12_units_fg_path


/--
[units_fg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
public abbrev units_fg := @_root_.units_fg_path

/--
[numberField_unit_decomposition](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
@[path]
private lemma numberField_unit_decomposition_path
  {K : Type*}
  [Field K]
  [NumberField K]
  {x : (𝓞 K)ˣ} :
-- imply
  ∃! ζe : torsion K × (Fin (rank K) → ℤ), x = ζe.1 * ∏ i, (fundSystem K i) ^ (ζe.2 i) :=
-- proof
  thm_15_13_number_field_case_path


/--
[numberField_unit_decomposition](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
public abbrev numberField_unit_decomposition := @_root_.numberField_unit_decomposition_path

/--
[regulator_pos_of_numberField](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
@[path]
private lemma regulator_pos_of_numberField_path
  {K : Type*}
  [Field K]
  [NumberField K] :
-- imply
  0 < regulator K :=
-- proof
  def_15_16_regulator_pos_path


/--
[regulator_pos_of_numberField](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
public abbrev regulator_pos_of_numberField := @_root_.regulator_pos_of_numberField_path

/--
[regulator_ne_zero_of_numberField](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
@[path]
private lemma regulator_ne_zero_of_numberField_path
  {K : Type*}
  [Field K]
  [NumberField K] :
-- imply
  regulator K ≠ 0 :=
-- proof
  def_15_16_regulator_ne_zero_path


/--
[regulator_ne_zero_of_numberField](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
public abbrev regulator_ne_zero_of_numberField := @_root_.regulator_ne_zero_of_numberField_path

/--
[regulator_eq_det_of_fundSystem](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletUnits.lean)
-/
@[path]
private lemma regulator_eq_det_of_fundSystem_path
  {K : Type*}
  [Field K]
  [NumberField K]
  {w' : InfinitePlace K}
-- given
  (e : {w // w ≠ w'} ≃ Fin (rank K)) :
-- imply
  regulator K =
    |(Matrix.of fun i w : {w // w ≠ w'} ↦ (mult w.val : ℝ) *
      Real.log (w.val (fundSystem K (e i) : K))).det| :=
-- proof
  def_15_16_regulator_eq_det_path e


-- created on 2026-10-23
-- updated on 2026-12-30