module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.NumberTheoryI.code.Ideles.Part3
open NumberField IsDedekindDomain Ideles
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[principalIdeles_discrete](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
@[path]
private lemma main
  {K : Type*}
  [Field K]
  [NumberField K] :
-- imply
  DiscreteTopology (principalIdeles K) := by
-- proof
  haveI : DiscreteTopology (NumberField.Adeles.principalSubgroup (K := K)) :=
    NumberField.Adeles.principalAdeles_discrete
  apply DiscreteTopology.of_continuous_injective
    (f := fun u => (⟨u.val.val, by
      obtain ⟨u, ⟨x, rfl⟩⟩ := u
      simp only [principalIdeleEmb, Units.map]
      exact ⟨x.val, rfl⟩⟩ : NumberField.Adeles.principalSubgroup (K := K)))
  · exact Continuous.subtype_mk (Units.continuous_val.comp continuous_subtype_val) _
  · intro ⟨a, ha⟩ ⟨b, hb⟩ h
    simp only [Subtype.mk.injEq] at h
    exact Subtype.ext (Units.val_injective h)


/--
[principalIdeles_discrete](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
public abbrev Ideles.principalIdeles_discrete := @_root_.main


/--
[adelicNorm_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
@[path]
private lemma adelicNorm_eq_path
  {K : Type*}
  [Field K]
  [NumberField K]
  {a : IdeleGroup K} :
-- imply
  adelicNorm K a = NumberField.Adeles.adelicAbsVal (a : NumberField.AdeleRing (𝓞 K) K) :=
-- proof
  rfl


/--
[adelicNorm_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
public abbrev Ideles.adelicNorm_eq := @_root_.adelicNorm_eq_path


/--
[mem_OneIdeleGroup](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
@[path]
private lemma mem_OneIdeleGroup_path
  {K : Type*}
  [Field K]
  [NumberField K]
  {a : IdeleGroup K} :
-- imply
  a ∈ OneIdeleGroup K ↔ adelicNorm K a = 1 :=
-- proof
  MonoidHom.mem_ker


/--
[mem_OneIdeleGroup](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
public abbrev Ideles.mem_OneIdeleGroup := @_root_.mem_OneIdeleGroup_path


/--
[mem_OneIdeleGroup_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
@[path]
private lemma mem_OneIdeleGroup_iff_path
  {K : Type*}
  [Field K]
  [NumberField K]
  {a : IdeleGroup K} :
-- imply
  a ∈ OneIdeleGroup K ↔ NumberField.Adeles.adelicAbsVal (a : NumberField.AdeleRing (𝓞 K) K) = 1 := by
-- proof
  rw [mem_OneIdeleGroup_path, adelicNorm_eq_path]


/--
[mem_OneIdeleGroup_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
public abbrev Ideles.mem_OneIdeleGroup_iff := @_root_.mem_OneIdeleGroup_iff_path


/--
[adelicAbsVal_algebraMap](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
@[path]
private lemma adelicAbsVal_algebraMap_path
  {K : Type*}
  [Field K]
  [NumberField K]
  {x : K} :
-- imply
  NumberField.Adeles.adelicAbsVal (algebraMap K (NumberField.AdeleRing (𝓞 K) K) x) = (∏ w : InfinitePlace K, w x ^ w.mult) * ∏ᶠ (w : FinitePlace K), w x := by
-- proof
  unfold NumberField.Adeles.adelicAbsVal
  congr 1
  · apply Finset.prod_congr rfl
    intro w _
    congr 1
    show ‖algebraMap K (w.Completion) x‖ = w x
    rw [show (algebraMap K w.Completion x) =
      (↑((WithAbs.equiv w.1).symm x) : w.Completion) from rfl]
    rw [NumberField.InfinitePlace.Completion.norm_coe]
    simp
  · have h_comp : ∀ v : HeightOneSpectrum (𝓞 K),
    ‖(algebraMap K (NumberField.AdeleRing (𝓞 K) K) x).2 v‖ =
      (FinitePlace.equivHeightOneSpectrum.symm v) x := by
    intro v
    show ‖algebraMap K (v.adicCompletion K) x‖ = _
    rw [FinitePlace.equivHeightOneSpectrum_symm_apply]; rfl
    rw [show (fun v => ‖(algebraMap K (NumberField.AdeleRing (𝓞 K) K) x).2 v‖) =
      (fun v => (FinitePlace.equivHeightOneSpectrum.symm v) x) from funext h_comp]
    exact @finprod_comp_equiv (HeightOneSpectrum (𝓞 K)) (FinitePlace K) ℝ _
      FinitePlace.equivHeightOneSpectrum.symm (f := fun w => w x)


/--
[adelicAbsVal_algebraMap](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
public abbrev Ideles.adelicAbsVal_algebraMap := @_root_.adelicAbsVal_algebraMap_path


/--
[principalIdeles_le_oneIdeleGroup](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
@[path]
private lemma principalIdeles_le_oneIdeleGroup_path
  {K : Type*}
  [Field K]
  [NumberField K] :
-- imply
  principalIdeles K ≤ OneIdeleGroup K := by
-- proof
  intro a ha
  rw [mem_OneIdeleGroup_iff_path]
  obtain ⟨u, rfl⟩ := ha
  show NumberField.Adeles.adelicAbsVal
    ((principalIdeleEmb K u : IdeleGroup K) : NumberField.AdeleRing (𝓞 K) K) = 1
  have hval : ((principalIdeleEmb K u : IdeleGroup K) : NumberField.AdeleRing (𝓞 K) K) =
    algebraMap K (NumberField.AdeleRing (𝓞 K) K) u.val := by
    simp [principalIdeleEmb, Units.map]
  rw [hval, adelicAbsVal_algebraMap_path]
  exact NumberField.prod_abs_eq_one (Units.ne_zero u)


/--
[principalIdeles_le_oneIdeleGroup](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
public abbrev Ideles.principalIdeles_le_oneIdeleGroup := @_root_.principalIdeles_le_oneIdeleGroup_path


/--
[finAdeleRing_openSet](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
@[path]
private lemma finAdeleRing_openSet_path
  {K : Type*}
  [Field K]
  [NumberField K]
  {S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))}
-- given
  (hS : S.Finite) :
-- imply
  IsOpen ({x : FiniteAdeleRing (𝓞 K) K | ∀ v ∉ S, x v ∈ (HeightOneSpectrum.adicCompletionIntegers K v : Set _)} : Set (FiniteAdeleRing (𝓞 K) K)) := by
-- proof
  have hle : Filter.cofinite ≤ Filter.principal Sᶜ := by
    rw [Filter.le_principal_iff]
    exact Filter.eventually_cofinite.mpr (by simp; exact hS)
  have hopen := (RestrictedProduct.isOpenEmbedding_inclusion_principal
    (fun v => Valued.isOpen_valuationSubring
      (HeightOneSpectrum.adicCompletion K v)) hle).isOpen_range
  convert hopen using 1
  rw [RestrictedProduct.range_inclusion]
  ext x
  simp only [Set.mem_setOf_eq, Filter.eventually_principal, Set.mem_compl_iff,
    HeightOneSpectrum.adicCompletionIntegers]; rfl


/--
[finAdeleRing_openSet](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
public abbrev Ideles.finAdeleRing_openSet := @_root_.finAdeleRing_openSet_path


/--
[locallyFinite_finNorm](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
@[path]
private lemma locallyFinite_finNorm_path
  {K : Type*}
  [Field K]
  [NumberField K] :
-- imply
  LocallyFinite (fun (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) => Function.mulSupport (fun (a : IdeleGroup K) => ‖(a : NumberField.AdeleRing (𝓞 K) K).2 v‖)) := by
-- proof
  intro a
  set S := {v : HeightOneSpectrum (𝓞 K) |
    (a : NumberField.AdeleRing (𝓞 K) K).2 v ∉
      (HeightOneSpectrum.adicCompletionIntegers K v : Set _)} ∪
    {v | (↑a⁻¹ : NumberField.AdeleRing (𝓞 K) K).2 v ∉
      (HeightOneSpectrum.adicCompletionIntegers K v : Set _)}
  have hSfin : S.Finite := by
    apply Set.Finite.union
    · exact Filter.eventually_cofinite.mp
      (a : NumberField.AdeleRing (𝓞 K) K).2.2
    · exact Filter.eventually_cofinite.mp
      (↑a⁻¹ : NumberField.AdeleRing (𝓞 K) K).2.2
  set W := {x : FiniteAdeleRing (𝓞 K) K | ∀ v ∉ S,
    x v ∈ (HeightOneSpectrum.adicCompletionIntegers K v : Set _)}
  set U := (fun b : IdeleGroup K =>
    (b : NumberField.AdeleRing (𝓞 K) K).2) ⁻¹' W ∩
    (fun b : IdeleGroup K =>
      (↑b⁻¹ : NumberField.AdeleRing (𝓞 K) K).2) ⁻¹' W
  have hUopen : IsOpen U :=
    ((finAdeleRing_openSet_path K S hSfin).preimage
      (continuous_snd.comp Units.continuous_val)).inter
    ((finAdeleRing_openSet_path K S hSfin).preimage
      (continuous_snd.comp Units.continuous_coe_inv))
  have haU : a ∈ U :=
    ⟨fun v hv => by_contra (fun h => hv (Set.mem_union_left _ h)),
      fun v hv => by_contra (fun h => hv (Set.mem_union_right _ h))⟩
  refine ⟨U, hUopen.mem_nhds haU, hSfin.subset fun v ⟨b, hb_ms, hb_U⟩ => ?_⟩
  rw [Function.mem_mulSupport] at hb_ms
  by_contra hv_notS
  have hb1_mem : (b : NumberField.AdeleRing (𝓞 K) K).2 v ∈
    (HeightOneSpectrum.adicCompletionIntegers K v : Set _) :=
    hb_U.1 v hv_notS
  have hb2_mem : (↑b⁻¹ : NumberField.AdeleRing (𝓞 K) K).2 v ∈
    (HeightOneSpectrum.adicCompletionIntegers K v : Set _) :=
    hb_U.2 v hv_notS
  have hn1 : ‖(b : NumberField.AdeleRing (𝓞 K) K).2 v‖ ≤ 1 :=
    Valued.toNormedField.norm_le_one_iff.mpr hb1_mem
  have hn2 : ‖(↑b⁻¹ : NumberField.AdeleRing (𝓞 K) K).2 v‖ ≤ 1 :=
    Valued.toNormedField.norm_le_one_iff.mpr hb2_mem
  have hmul : (↑b : NumberField.AdeleRing (𝓞 K) K).2 v *
    (↑b⁻¹ : NumberField.AdeleRing (𝓞 K) K).2 v = 1 := by
    change ((↑b : NumberField.AdeleRing (𝓞 K) K).2 *
      (↑b⁻¹ : NumberField.AdeleRing (𝓞 K) K).2) v =
      (1 : NumberField.AdeleRing (𝓞 K) K).2 v
    congr 1; exact congr_arg Prod.snd (Units.mul_inv b)
  have hnm : ‖(b : NumberField.AdeleRing (𝓞 K) K).2 v‖ *
    ‖(↑b⁻¹ : NumberField.AdeleRing (𝓞 K) K).2 v‖ = 1 := by
    rw [← norm_mul, hmul, norm_one]
  have hge : 1 ≤ ‖(b : NumberField.AdeleRing (𝓞 K) K).2 v‖ := by
    by_contra hlt; push Not at hlt
    linarith [mul_le_mul_of_nonneg_left hn2
      (norm_nonneg ((b : NumberField.AdeleRing (𝓞 K) K).2 v))]
  exact hb_ms (le_antisymm hn1 hge)


/--
[locallyFinite_finNorm](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
public abbrev Ideles.locallyFinite_finNorm := @_root_.locallyFinite_finNorm_path


/--
[continuous_adelicNorm](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
@[path]
private lemma continuous_adelicNorm_path
  {K : Type*}
  [Field K]
  [NumberField K] :
-- imply
  Continuous (adelicNorm K) := by
-- proof
  show Continuous (fun a : IdeleGroup K =>
    NumberField.Adeles.adelicAbsVal (a : NumberField.AdeleRing (𝓞 K) K))
  unfold NumberField.Adeles.adelicAbsVal
  apply Continuous.mul
  · apply continuous_finset_prod
    intro w _
    apply Continuous.pow
    apply continuous_norm.comp
    exact (continuous_apply w).comp
      (continuous_fst.comp Units.continuous_val)
  · apply continuous_finprod
    · intro v
      apply continuous_norm.comp
      exact (RestrictedProduct.continuous_eval v).comp
        (continuous_snd.comp Units.continuous_val)
    · exact locallyFinite_finNorm_path K


/--
[continuous_adelicNorm](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
public abbrev Ideles.continuous_adelicNorm := @_root_.continuous_adelicNorm_path


/--
[oneIdeles_isClosed_in_ideles](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
@[path]
private lemma oneIdeles_isClosed_in_ideles_path
  {K : Type*}
  [Field K]
  [NumberField K] :
-- imply
  IsClosed (OneIdeleGroup K : Set (IdeleGroup K)) := by
-- proof
  have h : (OneIdeleGroup K : Set (IdeleGroup K)) = adelicNorm K ⁻¹' {1} := by
    ext x; simp [OneIdeleGroup, MonoidHom.mem_ker]
  rw [h]
  exact isClosed_singleton.preimage (continuous_adelicNorm_path K)


/--
[oneIdeles_isClosed_in_ideles](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
public abbrev Ideles.oneIdeles_isClosed_in_ideles := @_root_.oneIdeles_isClosed_in_ideles_path


/--
[infiniteAdeleRing_units_isOpen](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
@[path]
private lemma infiniteAdeleRing_units_isOpen_path
  {K : Type*}
  [Field K]
  [NumberField K] :
-- imply
  IsOpen {x : InfiniteAdeleRing K | IsUnit x} := by
-- proof
  have heq : {x : InfiniteAdeleRing K | IsUnit x} =
    ⋂ w : InfinitePlace K, (fun x : InfiniteAdeleRing K => x w) ⁻¹' {a | IsUnit a} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage]
    exact Pi.isUnit_iff
  rw [heq]
  apply isOpen_iInter_of_finite
  intro w
  exact (Units.isOpen (R := w.Completion)).preimage (continuous_apply w)


/--
[infiniteAdeleRing_units_isOpen](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
public abbrev Ideles.infiniteAdeleRing_units_isOpen := @_root_.infiniteAdeleRing_units_isOpen_path


/--
[ring_inverse_prod_eq_of_isUnit](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
@[path]
private lemma ring_inverse_prod_eq_of_isUnit_path
  {K : Type*}
  [Field K]
  [NumberField K]
  [Ring A]
  [Ring B]
  {x : A × B}
-- given
  (hx : IsUnit x) :
-- imply
  Ring.inverse x = (Ring.inverse x.1, Ring.inverse x.2) := by
-- proof
  have h1 : IsUnit x.1 := (Prod.isUnit_iff.mp hx).1
  have h2 : IsUnit x.2 := (Prod.isUnit_iff.mp hx).2
  obtain ⟨u, rfl⟩ := hx
  rw [Ring.inverse_unit u]
  conv_rhs => rw [← h1.unit_spec, ← h2.unit_spec, Ring.inverse_unit, Ring.inverse_unit]
  ext
  · change (↑u⁻¹ : A × B).1 = ↑(h1.unit⁻¹ : Aˣ)
    have : h1.unit = (MulEquiv.prodUnits u).1 := by
      apply Units.val_injective; simp [IsUnit.unit_spec, MulEquiv.prodUnits]
    rw [this]; simp [MulEquiv.prodUnits]
  · change (↑u⁻¹ : A × B).2 = ↑(h2.unit⁻¹ : Bˣ)
    have : h2.unit = (MulEquiv.prodUnits u).2 := by
      apply Units.val_injective; simp [IsUnit.unit_spec, MulEquiv.prodUnits]
    rw [this]; simp [MulEquiv.prodUnits]


/--
[ring_inverse_prod_eq_of_isUnit](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
public abbrev Ideles.ring_inverse_prod_eq_of_isUnit := @_root_.ring_inverse_prod_eq_of_isUnit_path


/--
[infiniteAdeleRing_inverse_apply](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
@[path]
private lemma infiniteAdeleRing_inverse_apply_path
  {K : Type*}
  [Field K]
  [NumberField K]
  {x : InfiniteAdeleRing K}
  {w : InfinitePlace K}
-- given
  (hx : IsUnit x) :
-- imply
  (Ring.inverse x) w = Ring.inverse (x w) := by
-- proof
  rw [← hx.unit_spec, Ring.inverse_unit hx.unit]
  have hw : IsUnit ((↑hx.unit : InfiniteAdeleRing K) w) := hx.apply w
  conv_rhs => rw [← hw.unit_spec, Ring.inverse_unit]
  exact IsUnit.val_inv_apply hx w


/--
[infiniteAdeleRing_inverse_apply](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
public abbrev Ideles.infiniteAdeleRing_inverse_apply := @_root_.infiniteAdeleRing_inverse_apply_path


/--
[infiniteAdeleRing_continuousOn_ringInverse](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
@[path]
private lemma infiniteAdeleRing_continuousOn_ringInverse_path
  {K : Type*}
  [Field K]
  [NumberField K] :
-- imply
  ContinuousOn Ring.inverse {x : InfiniteAdeleRing K | IsUnit x} := by
-- proof
  have hcongr : ∀ x ∈ {x : InfiniteAdeleRing K | IsUnit x},
    Ring.inverse x = (fun y : InfiniteAdeleRing K => fun w => Ring.inverse (y w)) x := by
    intro x hx; funext w; exact infiniteAdeleRing_inverse_apply_path K x hx w
  refine ContinuousOn.congr ?_ hcongr
  apply continuousOn_pi.mpr
  intro w
  have : (fun (y : InfiniteAdeleRing K) => Ring.inverse (y w)) =
    (fun a : w.Completion => Ring.inverse a) ∘ (fun y : InfiniteAdeleRing K => y w) := rfl
  rw [this]
  refine ContinuousOn.comp (t := {a : w.Completion | IsUnit a})
    ?_ (continuous_apply w).continuousOn ?_
  · intro a (ha : IsUnit a)
    exact (NormedRing.inverse_continuousAt ha.unit).continuousWithinAt
  · intro x (hx : IsUnit x); exact hx.apply w


/--
[infiniteAdeleRing_continuousOn_ringInverse](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
public abbrev Ideles.infiniteAdeleRing_continuousOn_ringInverse := @_root_.infiniteAdeleRing_continuousOn_ringInverse_path


/--
[finiteAdeleRing_inverse_apply](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
@[path]
private lemma finiteAdeleRing_inverse_apply_path
  {K : Type*}
  [Field K]
  [NumberField K]
  {x : FiniteAdeleRing (𝓞 K) K}
  {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
-- given
  (hx : IsUnit x) :
-- imply
  (Ring.inverse x) v = Ring.inverse (x v) := by
-- proof
  obtain ⟨u, rfl⟩ := hx
  have hv : IsUnit ((↑u : FiniteAdeleRing (𝓞 K) K) v) :=
    ⟨⟨(↑u : FiniteAdeleRing (𝓞 K) K) v, (↑(u⁻¹ : _ˣ) : FiniteAdeleRing (𝓞 K) K) v,
      DFunLike.congr_fun u.val_inv v, DFunLike.congr_fun u.inv_val v⟩, rfl⟩
  rw [Ring.inverse_unit u, ← hv.unit_spec, Ring.inverse_unit]
  have hue : hv.unit = ⟨(↑u : FiniteAdeleRing _ K) v, (↑(u⁻¹ : _ˣ) : FiniteAdeleRing _ K) v,
    DFunLike.congr_fun u.val_inv v, DFunLike.congr_fun u.inv_val v⟩ :=
    Units.val_injective hv.unit_spec
  rw [hue]; rfl


/--
[finiteAdeleRing_inverse_apply](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
public abbrev Ideles.finiteAdeleRing_inverse_apply := @_root_.finiteAdeleRing_inverse_apply_path


/--
[finiteAdeleRing_continuousOn_ringInverse](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
@[path]
private lemma finiteAdeleRing_continuousOn_ringInverse_path
  {K : Type*}
  [Field K]
  [NumberField K] :
-- imply
  ContinuousOn Ring.inverse {x : FiniteAdeleRing (𝓞 K) K | IsUnit x} :=
-- proof
  finiteAdeleRing_continuousOn_ringInverse' K


/--
[finiteAdeleRing_continuousOn_ringInverse](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
public abbrev Ideles.finiteAdeleRing_continuousOn_ringInverse := @_root_.finiteAdeleRing_continuousOn_ringInverse_path


/--
[adeleRing_continuousOn_ringInverse](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
@[path]
private lemma adeleRing_continuousOn_ringInverse_path
  {K : Type*}
  [Field K]
  [NumberField K] :
-- imply
  ContinuousOn Ring.inverse {x : NumberField.AdeleRing (𝓞 K) K | IsUnit x} := by
-- proof
  apply ContinuousOn.congr _ (fun x hx => ring_inverse_prod_eq_of_isUnit_path x hx)
  exact ContinuousOn.prodMk
    ((infiniteAdeleRing_continuousOn_ringInverse_path K).comp continuous_fst.continuousOn
      (fun x hx => (Prod.isUnit_iff.mp hx).1))
    ((finiteAdeleRing_continuousOn_ringInverse_path K).comp continuous_snd.continuousOn
      (fun x hx => (Prod.isUnit_iff.mp hx).2))


/--
[adeleRing_continuousOn_ringInverse](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
public abbrev Ideles.adeleRing_continuousOn_ringInverse := @_root_.adeleRing_continuousOn_ringInverse_path


/--
[adeleRing_isEmbedding_units_val](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
@[path]
private lemma adeleRing_isEmbedding_units_val_path
  {K : Type*}
  [Field K]
  [NumberField K] :
-- imply
  Topology.IsEmbedding (Units.val : (NumberField.AdeleRing (𝓞 K) K)ˣ → NumberField.AdeleRing (𝓞 K) K) :=
-- proof
  Units.isEmbedding_val_mk' (f := Ring.inverse)
    (adeleRing_continuousOn_ringInverse_path K)
    (fun u => Ring.inverse_unit u)


/--
[adeleRing_isEmbedding_units_val](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
public abbrev Ideles.adeleRing_isEmbedding_units_val := @_root_.adeleRing_isEmbedding_units_val_path


/--
[oneIdeles_topology_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
@[path]
private lemma oneIdeles_topology_eq_path
  {K : Type*}
  [Field K]
  [NumberField K] :
-- imply
  (instTopologicalSpaceSubtype : TopologicalSpace (OneIdeleGroup K)) = TopologicalSpace.induced (fun (x : OneIdeleGroup K) => (x.val : NumberField.AdeleRing (𝓞 K) K)) inferInstance := by
-- proof
  have hemb := adeleRing_isEmbedding_units_val_path K
  simp only [instTopologicalSpaceSubtype, hemb.isInducing.eq_induced, induced_compose]
  rfl


/--
[oneIdeles_topology_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
public abbrev Ideles.oneIdeles_topology_eq := @_root_.oneIdeles_topology_eq_path


/--
[oneIdeles_isClosed](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
@[path]
private lemma oneIdeles_isClosed_path
  {K : Type*}
  [Field K]
  [NumberField K] :
-- imply
  IsClosed (OneIdeleGroup K : Set (IdeleGroup K)) :=
-- proof
  oneIdeles_isClosed_in_ideles_path K


/--
[oneIdeles_isClosed](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
public abbrev Ideles.oneIdeles_isClosed := @_root_.oneIdeles_isClosed_path


/--
[adelic_box_isCompact](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
@[path]
private lemma adelic_box_isCompact_path
  {K : Type*}
  [Field K]
  [NumberField K]
  {a : NumberField.AdeleRing (𝓞 K) K} :
-- imply
  IsCompact {x : NumberField.AdeleRing (𝓞 K) K | ∀ v : NumberField.Adeles.Place K, NumberField.Adeles.placeNormAdele v x ≤ NumberField.Adeles.placeNormAdele v a} := by
-- proof
  have heq : {x : NumberField.AdeleRing (𝓞 K) K |
    ∀ v : NumberField.Adeles.Place K,
      NumberField.Adeles.placeNormAdele v x ≤
        NumberField.Adeles.placeNormAdele v a} =
    {y : InfiniteAdeleRing K | ∀ w : InfinitePlace K, ‖y w‖ ≤ ‖a.1 w‖} ×ˢ
    {z : FiniteAdeleRing (𝓞 K) K | ∀ v : HeightOneSpectrum (𝓞 K), ‖z v‖ ≤ ‖a.2 v‖} := by
    ext ⟨x_inf, x_fin⟩
    simp only [Set.mem_setOf_eq, Set.mem_prod]
    constructor
    · intro h
      exact ⟨fun w => h (.infinite w), fun v => h (.finite v)⟩
    · intro ⟨h_inf, h_fin⟩ v
      match v with
      | .infinite w => exact h_inf w
      | .finite vi => exact h_fin vi
  rw [heq]
  have h_inf : IsCompact {y : InfiniteAdeleRing K | ∀ w : InfinitePlace K, ‖y w‖ ≤ ‖a.1 w‖} := by
    have : {y : InfiniteAdeleRing K | ∀ w : InfinitePlace K, ‖y w‖ ≤ ‖a.1 w‖} =
      Set.univ.pi (fun w => Metric.closedBall (0 : (InfinitePlace.Completion w)) ‖a.1 w‖) := by
      ext y
      simp only [Set.mem_setOf_eq]
      show (∀ (w : InfinitePlace K), ‖y w‖ ≤ ‖a.1 w‖) ↔
        ∀ (i : InfinitePlace K), i ∈ Set.univ → y i ∈ Metric.closedBall 0 ‖a.1 i‖
      simp [Metric.mem_closedBall, dist_zero_right]
    rw [this]
    exact isCompact_univ_pi fun w => isCompact_closedBall 0 ‖a.1 w‖
  have h_fin : IsCompact {z : FiniteAdeleRing (𝓞 K) K |
    ∀ v : HeightOneSpectrum (𝓞 K), ‖z v‖ ≤ ‖a.2 v‖} := by
    open RestrictedProduct Set Filter in
    set S : Set (HeightOneSpectrum (𝓞 K)) :=
      {v | (a.2 : (v : HeightOneSpectrum (𝓞 K)) → v.adicCompletion K) v ∈
        (v.adicCompletionIntegers K : Set (v.adicCompletion K))} with S_def
    have hS_cofin : cofinite ≤ 𝓟 S := by
      rw [le_principal_iff, Filter.mem_cofinite]
      have hmem := a.2.property
      simp only [Filter.Eventually, Filter.mem_cofinite] at hmem
      exact hmem
    set piBox : Set ((v : HeightOneSpectrum (𝓞 K)) → v.adicCompletion K) :=
      univ.pi (fun v => Metric.closedBall 0 ‖a.2 v‖) with piBox_def
    have piBox_compact : IsCompact piBox :=
      isCompact_univ_pi fun v => isCompact_closedBall 0 ‖a.2 v‖
    have mem_integers_iff : ∀ (v : HeightOneSpectrum (𝓞 K)) (x : v.adicCompletion K),
      x ∈ (v.adicCompletionIntegers K : Set (v.adicCompletion K)) ↔
      Valued.v x ≤ 1 := by
      intro v x
      exact HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 K) K v
    have norm_le_val : ∀ (v : HeightOneSpectrum (𝓞 K)) (x y : v.adicCompletion K),
      ‖x‖ ≤ ‖y‖ ↔ Valued.v x ≤ Valued.v y := by
      intro v x y
      exact Valued.toNormedField.norm_le_iff
    have piBox_sub_range : piBox ⊆ range (DFunLike.coe :
      (Πʳ v : HeightOneSpectrum (𝓞 K), [(v.adicCompletion K),
        ↑(v.adicCompletionIntegers K)]_[𝓟 S]) → _) := by
      rw [range_coe_principal]
      intro f hf v hv
      simp only [piBox_def, mem_univ_pi, Metric.mem_closedBall, dist_zero_right] at hf
      change Valued.v (f v) ≤ 1
      have hav : Valued.v ((a.2 : (v : HeightOneSpectrum (𝓞 K)) → v.adicCompletion K) v) ≤ 1 := by
        have := hv
        change (a.2 : (v : HeightOneSpectrum (𝓞 K)) → v.adicCompletion K) v ∈
          (↑(v.adicCompletionIntegers K) : Set (v.adicCompletion K)) at this
        rwa [SetLike.mem_coe, HeightOneSpectrum.mem_adicCompletionIntegers] at this
      exact le_trans ((norm_le_val v _ _).mp (hf v)) hav
    have h_compact_principal : IsCompact ((DFunLike.coe :
      (Πʳ v : HeightOneSpectrum (𝓞 K), [(v.adicCompletion K),
        ↑(v.adicCompletionIntegers K)]_[𝓟 S]) → _) ⁻¹' piBox) :=
      (isEmbedding_coe_of_principal.isCompact_preimage_iff piBox_sub_range).mpr piBox_compact
    have h_box_eq : {z : FiniteAdeleRing (𝓞 K) K |
      ∀ v : HeightOneSpectrum (𝓞 K), ‖z v‖ ≤ ‖a.2 v‖} =
      (inclusion _ _ hS_cofin) '' ((DFunLike.coe :
        (Πʳ v : HeightOneSpectrum (𝓞 K), [(v.adicCompletion K),
          ↑(v.adicCompletionIntegers K)]_[𝓟 S]) → _) ⁻¹' piBox) := by
      ext z
      constructor
      · intro hz
        simp only [mem_setOf_eq] at hz
        have hz_mem : ∀ v ∈ S, (z : (v : HeightOneSpectrum (𝓞 K)) → v.adicCompletion K) v ∈
          (v.adicCompletionIntegers K : Set (v.adicCompletion K)) := by
          intro v hv
          rw [SetLike.mem_coe, HeightOneSpectrum.mem_adicCompletionIntegers]
          have hav : Valued.v ((a.2 : (v : HeightOneSpectrum (𝓞 K)) → v.adicCompletion K) v) ≤ 1 := by
            rwa [← HeightOneSpectrum.mem_adicCompletionIntegers, ← SetLike.mem_coe]
          exact le_trans ((norm_le_val v _ _).mp (hz v)) hav
        have hz_principal : ∀ᶠ v in 𝓟 S,
          (z : (v : HeightOneSpectrum (𝓞 K)) → v.adicCompletion K) v ∈
          (v.adicCompletionIntegers K : Set (v.adicCompletion K)) :=
          Filter.eventually_principal.mpr hz_mem
        let z' : Πʳ v : HeightOneSpectrum (𝓞 K), [(v.adicCompletion K),
          ↑(v.adicCompletionIntegers K)]_[𝓟 S] :=
          ⟨(z : (v : HeightOneSpectrum (𝓞 K)) → v.adicCompletion K), hz_principal⟩
        refine ⟨z', ?_, ?_⟩
        ·
          simp only [mem_preimage, piBox_def, mem_univ_pi, Metric.mem_closedBall, dist_zero_right]
          intro v
          show ‖(z : (v : HeightOneSpectrum (𝓞 K)) → v.adicCompletion K) v‖ ≤ ‖a.2 v‖
          exact hz v
        ·
          rfl
      · intro ⟨w, hw, hwz⟩
        simp only [mem_setOf_eq]
        intro v
        simp only [mem_preimage, piBox_def, mem_univ_pi, Metric.mem_closedBall, dist_zero_right] at hw
        rw [show (z : (v : HeightOneSpectrum (𝓞 K)) → v.adicCompletion K) v =
          (w : (v : HeightOneSpectrum (𝓞 K)) → v.adicCompletion K) v from by
          have := congr_fun (congr_arg Subtype.val hwz) v
          simp only [inclusion_apply] at this
          exact this.symm]
        exact hw v
    rw [h_box_eq]
    exact h_compact_principal.image (continuous_inclusion hS_cofin)
  exact h_inf.prod h_fin


/--
[adelic_box_isCompact](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
public abbrev Ideles.adelic_box_isCompact := @_root_.adelic_box_isCompact_path


/--
[adelicAbsVal_mul](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
@[path]
private lemma adelicAbsVal_mul_path
  {K : Type*}
  [Field K]
  [NumberField K]
  {a b : NumberField.AdeleRing (𝓞 K) K}
-- given
  (ha : (Function.mulSupport (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) => ‖a.2 v‖)).Finite)
  (hb : (Function.mulSupport (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) => ‖b.2 v‖)).Finite) :
-- imply
  NumberField.Adeles.adelicAbsVal (a * b) = NumberField.Adeles.adelicAbsVal a * NumberField.Adeles.adelicAbsVal b := by
-- proof
  unfold NumberField.Adeles.adelicAbsVal
  have hinf : (∏ w : InfinitePlace K,
    ‖(a * b).1 w‖ ^ w.mult) =
    (∏ w, ‖a.1 w‖ ^ w.mult) *
    (∏ w, ‖b.1 w‖ ^ w.mult) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl; intro w _
    have hmul : (a * b).1 w = a.1 w * b.1 w := rfl
    rw [hmul]
    have hn : ‖a.1 w * b.1 w‖ = ‖a.1 w‖ * ‖b.1 w‖ :=
      NormedField.norm_mul _ _
    erw [hn, mul_pow]
  have hfmul : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
    ‖(a * b).2 v‖ = ‖a.2 v‖ * ‖b.2 v‖ := by
    intro v
    have : (a * b).2 v = a.2 v * b.2 v := rfl
    rw [this, norm_mul]
  have hfin : (∏ᶠ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
    ‖(a * b).2 v‖) =
    (∏ᶠ v, ‖a.2 v‖) * (∏ᶠ v, ‖b.2 v‖) := by
    rw [show (fun v => ‖(a * b).2 v‖) =
      (fun v => ‖a.2 v‖ * ‖b.2 v‖) from funext hfmul]
    exact finprod_mul_distrib ha hb
  rw [hinf, hfin]; ring


/--
[adelicAbsVal_mul](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
public abbrev Ideles.adelicAbsVal_mul := @_root_.adelicAbsVal_mul_path


/--
[placeNormAdele_mul](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
@[path]
private lemma placeNormAdele_mul_path
  {K : Type*}
  [Field K]
  [NumberField K]
  {v : NumberField.Adeles.Place K}
  {a b : NumberField.AdeleRing (𝓞 K) K} :
-- imply
  NumberField.Adeles.placeNormAdele v (a * b) = NumberField.Adeles.placeNormAdele v a * NumberField.Adeles.placeNormAdele v b := by
-- proof
  cases v with
  | finite vi =>
    show ‖(a * b).2 vi‖ = ‖a.2 vi‖ * ‖b.2 vi‖
    have : (a * b).2 vi = a.2 vi * b.2 vi := rfl
    rw [this]
    exact NormedField.norm_mul (a.2 vi) (b.2 vi)
  | infinite w =>
    show ‖(a * b).1 w‖ = ‖a.1 w‖ * ‖b.1 w‖
    have : (a * b).1 w = a.1 w * b.1 w := rfl
    rw [this]
    exact NormedField.norm_mul (a.1 w) (b.1 w)


/--
[placeNormAdele_mul](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
public abbrev Ideles.placeNormAdele_mul := @_root_.placeNormAdele_mul_path


/--
[adelic_box_surjects_onto_quotient](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
@[path]
private lemma adelic_box_surjects_onto_quotient_path
  {K : Type*}
  [Field K]
  [NumberField K]
  {a : NumberField.AdeleRing (𝓞 K) K}
-- given
  (ha : NumberField.Adeles.adelicAbsVal a > Classical.choose (NumberField.Adeles.adelic_blichfeldt_minkowski (K := K)))
  (ha_fin : (Function.mulSupport (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) => ‖a.2 v‖)).Finite) :
-- imply
  ∀ q : (OneIdeleGroup K) ⧸ (principalIdeles K).subgroupOf (OneIdeleGroup K), ∃ c ∈ (Subtype.val ⁻¹' (Units.val ⁻¹' {x : NumberField.AdeleRing (𝓞 K) K | ∀ v : NumberField.Adeles.Place K, NumberField.Adeles.placeNormAdele v x ≤ NumberField.Adeles.placeNormAdele v a} : Set (IdeleGroup K)) : Set (OneIdeleGroup K)), QuotientGroup.mk' _ c = q := by
-- proof
  intro q
  obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective _ q
  obtain ⟨hB_pos, hBM⟩ :=
    Classical.choose_spec (NumberField.Adeles.adelic_blichfeldt_minkowski (K := K))
  set B := Classical.choose (NumberField.Adeles.adelic_blichfeldt_minkowski (K := K))
  set a' : NumberField.AdeleRing (𝓞 K) K :=
    a * (↑(u.val⁻¹) : NumberField.AdeleRing (𝓞 K) K) with ha'_def
  have ha'_gt : NumberField.Adeles.adelicAbsVal a' > B := by
    rw [ha'_def, adelicAbsVal_mul_path K a _ ha_fin
      (adeleRing_unit_fin_norm_finMulSupport K u.val⁻¹)]
    have hu_norm : NumberField.Adeles.adelicAbsVal
      (↑(u.val⁻¹) : NumberField.AdeleRing (𝓞 K) K) = 1 := by
      rw [← adelicNorm_eq_path]
      have : adelicNorm K u.val = 1 := (mem_OneIdeleGroup_path K _).mp u.prop
      have : adelicNorm K (u.val⁻¹) = 1 := by
        rw [map_inv, ‹adelicNorm K u.val = 1›, inv_one]
      exact this
    rwa [hu_norm, mul_one]
  obtain ⟨z, hz_ne, hz_bound⟩ := hBM a' ha'_gt
  let z' : Kˣ := Units.mk0 z hz_ne
  let zu : IdeleGroup K := principalIdeleEmb K z' * u.val
  have hzu_mem : zu ∈ OneIdeleGroup K := by
    rw [mem_OneIdeleGroup_path]
    show adelicNorm K (principalIdeleEmb K z' * u.val) = 1
    rw [map_mul]
    have h1 : adelicNorm K (principalIdeleEmb K z') = 1 :=
      (mem_OneIdeleGroup_path K _).mp (principalIdeles_le_oneIdeleGroup_path K ⟨z', rfl⟩)
    have h2 : adelicNorm K u.val = 1 :=
      (mem_OneIdeleGroup_path K _).mp u.prop
    rw [h1, h2, mul_one]
  let c : OneIdeleGroup K := ⟨zu, hzu_mem⟩
  refine ⟨c, ?_, ?_⟩
  ·
    intro v
    show NumberField.Adeles.placeNormAdele v
      (↑(principalIdeleEmb K z' * u.val) : NumberField.AdeleRing (𝓞 K) K) ≤
      NumberField.Adeles.placeNormAdele v a
    have hzu_val : (↑(principalIdeleEmb K z' * u.val) : NumberField.AdeleRing (𝓞 K) K) =
      (principalIdeleEmb K z').val * u.val.val := by
      exact Units.val_mul _ _
    rw [hzu_val, placeNormAdele_mul_path K]
    have hprinc_val : (principalIdeleEmb K z' : IdeleGroup K).val =
      algebraMap K (NumberField.AdeleRing (𝓞 K) K) z := by
      simp [principalIdeleEmb, Units.map]
      rfl
    rw [hprinc_val]
    have hzv := hz_bound v
    rw [ha'_def, placeNormAdele_mul_path K] at hzv
    have hu_inv_mul : NumberField.Adeles.placeNormAdele v
      (↑(u.val⁻¹) : NumberField.AdeleRing (𝓞 K) K) *
      NumberField.Adeles.placeNormAdele v (↑u.val : NumberField.AdeleRing (𝓞 K) K) = 1 := by
      rw [← placeNormAdele_mul_path K]
      have : (↑(u.val⁻¹) : NumberField.AdeleRing (𝓞 K) K) *
        (↑u.val : NumberField.AdeleRing (𝓞 K) K) = 1 := by
        rw [← Units.val_mul, inv_mul_cancel]
        rfl
      rw [this]
      unfold NumberField.Adeles.placeNormAdele
      cases v with
      | finite vi => simp [show (1 : NumberField.AdeleRing (𝓞 K) K).2 vi = 1 from rfl, norm_one]
      | infinite w => simp [show (1 : NumberField.AdeleRing (𝓞 K) K).1 w = 1 from rfl, norm_one]
    calc NumberField.Adeles.placeNormAdele v (algebraMap K _ z) *
      NumberField.Adeles.placeNormAdele v (↑u.val : NumberField.AdeleRing (𝓞 K) K)
      ≤ (NumberField.Adeles.placeNormAdele v a *
        NumberField.Adeles.placeNormAdele v
          (↑(u.val⁻¹) : NumberField.AdeleRing (𝓞 K) K)) *
        NumberField.Adeles.placeNormAdele v (↑u.val : NumberField.AdeleRing (𝓞 K) K) := by
        gcongr
        · unfold NumberField.Adeles.placeNormAdele; cases v with
          | finite vi => exact norm_nonneg _
          | infinite w => exact norm_nonneg _
      _ = NumberField.Adeles.placeNormAdele v a *
        (NumberField.Adeles.placeNormAdele v
          (↑(u.val⁻¹) : NumberField.AdeleRing (𝓞 K) K) *
        NumberField.Adeles.placeNormAdele v (↑u.val : NumberField.AdeleRing (𝓞 K) K)) := by
        ring
      _ = NumberField.Adeles.placeNormAdele v a * 1 := by rw [hu_inv_mul]
      _ = NumberField.Adeles.placeNormAdele v a := by ring
  ·
    rw [QuotientGroup.mk'_eq_mk']
    refine ⟨⟨(principalIdeleEmb K z')⁻¹, ?princ_in_one⟩, ?mem_princ, ?cmz_eq_u⟩
    case princ_in_one =>
      exact principalIdeles_le_oneIdeleGroup_path K
        (Subgroup.inv_mem _ ⟨z', rfl⟩)
    case mem_princ =>
      rw [Subgroup.mem_subgroupOf]
      exact Subgroup.inv_mem _ ⟨z', rfl⟩
    case cmz_eq_u =>
      ext1
      show principalIdeleEmb K z' * u.val * (principalIdeleEmb K z')⁻¹ = u.val
      rw [mul_comm (principalIdeleEmb K z') u.val, mul_inv_cancel_right]


/--
[adelic_box_surjects_onto_quotient](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
public abbrev Ideles.adelic_box_surjects_onto_quotient := @_root_.adelic_box_surjects_onto_quotient_path


/--
[fujisaki_lemma_discrete](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
@[path]
private lemma fujisaki_lemma_discrete_path
  {K : Type*}
  [Field K]
  [NumberField K] :
-- imply
  DiscreteTopology ((principalIdeles K).subgroupOf (OneIdeleGroup K)) := by
-- proof
  haveI := main K
  apply DiscreteTopology.of_continuous_injective
    (f := fun (x : (principalIdeles K).subgroupOf (OneIdeleGroup K)) =>
      (⟨x.val.val, x.prop⟩ : (principalIdeles K)))
  · exact Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
  · intro ⟨⟨a, ha⟩, ha'⟩ ⟨⟨b, hb⟩, hb'⟩ h
    simp only [Subtype.mk.injEq] at h
    exact Subtype.ext (Subtype.ext h)


/--
[fujisaki_lemma_discrete](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
public abbrev Ideles.fujisaki_lemma_discrete := @_root_.fujisaki_lemma_discrete_path


/--
[compact_totally_disconnected_is_profinite](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
@[path]
private lemma compact_totally_disconnected_is_profinite_path
  {G : Type}
  [Group G]
  [TopologicalSpace G]
  [IsTopologicalGroup G]
  [T2Space G]
  [CompactSpace G]
  [TotallyDisconnectedSpace G] :
-- imply
  IsProfiniteGroup G := by
-- proof
  let P := ProfiniteGrp.of G
  have e := ProfiniteGrp.continuousMulEquivLimittoFiniteQuotientFunctor P
  exact ⟨OpenNormalSubgroup G, inferInstance, P.toFiniteQuotientFunctor, ⟨e⟩⟩


/--
[compact_totally_disconnected_is_profinite](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
public abbrev Ideles.compact_totally_disconnected_is_profinite := @_root_.compact_totally_disconnected_is_profinite_path


/--
[profinite_iff_totallyDisconnected_compact](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
@[path]
private lemma profinite_iff_totallyDisconnected_compact_path
  {G : Type}
  [Group G]
  [TopologicalSpace G]
  [IsTopologicalGroup G]
  [T2Space G] :
-- imply
  IsProfiniteGroup G ↔ (CompactSpace G ∧ TotallyDisconnectedSpace G) where mp h := by
-- proof
  refine ⟨?_, ?_⟩
  · obtain ⟨J, hJ, F, ⟨e⟩⟩ := h.isInverseLimitOfFiniteGroups
    exact e.toHomeomorph.symm.compactSpace
  · obtain ⟨J, hJ, F, ⟨e⟩⟩ := h.isInverseLimitOfFiniteGroups
    exact e.toHomeomorph.symm.totallyDisconnectedSpace
  mpr h := by
    haveI := h.1
    haveI := h.2
    exact compact_totally_disconnected_is_profinite_path G


/--
[profinite_iff_totallyDisconnected_compact](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
public abbrev Ideles.profinite_iff_totallyDisconnected_compact := @_root_.profinite_iff_totallyDisconnected_compact_path


/--
[profiniteCompletion_denseRange](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
@[path]
private lemma profiniteCompletion_denseRange_path
  {G : Type*}
  [Group G]
  [TopologicalSpace G]
  [IsTopologicalGroup G] :
-- imply
  DenseRange (toProfiniteCompletion G) := by
-- proof
  intro x
  rw [mem_closure_iff]
  intro O hO hxO
  rw [isOpen_induced_iff] at hO
  obtain ⟨U, hUopen, hU⟩ := hO
  have hxU : x.val ∈ U := by rw [← hU] at hxO; exact hxO
  rw [isOpen_pi_iff] at hUopen
  obtain ⟨I, u, hIu, hpiU⟩ := hUopen x.val hxU
  by_cases hI : I.Nonempty
  · let N₀ := I.inf' hI id
    have hN₀_le : ∀ N ∈ I, N₀ ≤ N := fun N hN => Finset.inf'_le id hN
    obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective (N₀ : Subgroup G) (x.val N₀)
    refine ⟨toProfiniteCompletion G g, ?_, ⟨g, rfl⟩⟩
    rw [← hU]
    show (toProfiniteCompletion G g).val ∈ U
    apply hpiU
    intro N hN
    suffices h : (toProfiniteCompletion G g).val N = x.val N by
      rw [h]; exact (hIu N (Finset.mem_coe.mp hN)).2
    show QuotientGroup.mk' _ g = x.val N
    have hcompat := x.prop N₀ N (hN₀_le N (Finset.mem_coe.mp hN))
    have htrans : profiniteTransitionMap N₀ N (hN₀_le N (Finset.mem_coe.mp hN))
      (QuotientGroup.mk' _ g) = QuotientGroup.mk' _ g := by
      simp [profiniteTransitionMap]
    rw [← hcompat, ← hg, htrans]
  · rw [Finset.not_nonempty_iff_eq_empty] at hI
    refine ⟨toProfiniteCompletion G 1, ?_, ⟨1, rfl⟩⟩
    rw [← hU]
    show (toProfiniteCompletion G 1).val ∈ U
    apply hpiU
    rw [hI]
    simp [Set.pi]


/--
[profiniteCompletion_denseRange](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
public abbrev Ideles.profiniteCompletion_denseRange := @_root_.profiniteCompletion_denseRange_path


/--
[profiniteGroup_iso_invLim_quotients](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
@[path]
private lemma profiniteGroup_iso_invLim_quotients_path
  {G : Type*}
  [Group G]
  [TopologicalSpace G]
  [IsTopologicalGroup G]
  [T2Space G]
  [IsProfiniteGroup G] :
-- imply
  ∃ (J : Type) (_ : SmallCategory J) (F : Functor J FiniteGrp.{0}), Nonempty (G ≃ₜ* ProfiniteGrp.limit (F ⋙ forget₂ FiniteGrp ProfiniteGrp)) ∧ ∀ j : J, ∃ U : OpenNormalSubgroup G, Nonempty ((F.obj j : Type _) ≃* G ⧸ (U : Subgroup G)) := by
-- proof
  obtain ⟨J₀, hJ₀, F₀, ⟨e₀⟩⟩ := IsProfiniteGroup.isInverseLimitOfFiniteGroups (G := G)
  let L := ProfiniteGrp.limit (F₀ ⋙ forget₂ FiniteGrp ProfiniteGrp)
  have e_L := ProfiniteGrp.continuousMulEquivLimittoFiniteQuotientFunctor L
  refine ⟨OpenNormalSubgroup L, inferInstance, L.toFiniteQuotientFunctor,
    ⟨e₀.trans e_L⟩, fun j => ?_⟩
  exact ⟨OpenNormalSubgroup.comapContinuousMulEquiv e₀ j,
    ⟨quotientMulEquivOfContinuousMulEquiv e₀ j⟩⟩


/--
[profiniteGroup_iso_invLim_quotients](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
public abbrev Ideles.profiniteGroup_iso_invLim_quotients := @_root_.profiniteGroup_iso_invLim_quotients_path


/--
[isClosed_finiteIndexNormal_of_bijective_abstractCompletion](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
@[path]
private lemma isClosed_finiteIndexNormal_of_bijective_abstractCompletion_path
  {G : Type*}
  [Group G]
  [TopologicalSpace G]
  [IsTopologicalGroup G]
  [T2Space G]
  [CompactSpace G]
  [TotallyDisconnectedSpace G]
  {N : _root_.FiniteIndexNormalSubgroup G}
-- given
  (hbij : Function.Bijective (toAbstractProfiniteCompletion G)) :
-- imply
  IsClosed (N.toSubgroup : Set G) := by
-- proof
  haveI := N.isNormal'
  haveI := N.isFiniteIndex'
  apply Subgroup.isClosed_of_isOpen
  haveI : N.toSubgroup.topologicalClosure.Normal :=
    Subgroup.is_normal_topologicalClosure N.toSubgroup
  haveI : N.toSubgroup.topologicalClosure.FiniteIndex :=
    Subgroup.finiteIndex_of_le N.toSubgroup.le_topologicalClosure
  have hNcl_open : IsOpen (N.toSubgroup.topologicalClosure : Set G) :=
    N.toSubgroup.topologicalClosure.isOpen_of_isClosed_of_finiteIndex
      N.toSubgroup.isClosed_topologicalClosure
  suffices hcl : N.toSubgroup.topologicalClosure = N.toSubgroup by rw [← hcl]; exact hNcl_open
  refine le_antisymm ?_ N.toSubgroup.le_topologicalClosure
  let ψ := lift (GrpCat.ofHom (MonoidHom.id G) :
    GrpCat.of G ⟶ GrpCat.of (ProfiniteGrp.of G))
  have hψη : ∀ g : G, ψ.hom (etaFn (GrpCat.of G) g) = g := by
    intro g
    have h := lift_eta (GrpCat.ofHom (MonoidHom.id G) :
      GrpCat.of G ⟶ GrpCat.of (of G))
    exact congrFun (congrArg (fun f => f.hom) h) g
  have hη_surj : Function.Surjective (etaFn (GrpCat.of G)) := by
    intro ⟨f, hf⟩
    have hf' : ∀ (N₁ N₂ : _root_.FiniteIndexNormalSubgroup G) (h : N₁ ≤ N₂),
      abstractTransitionMap N₁ N₂ h (f N₁) = f N₂ := by
      intro N₁ N₂ h
      exact hf (homOfLE h)
    obtain ⟨g, hg⟩ := hbij.2 ⟨f, hf'⟩
    refine ⟨g, Subtype.ext (funext fun M => ?_)⟩
    have := congr_arg (fun x => x.val M) hg
    simp only [toAbstractProfiniteCompletion, MonoidHom.coe_mk, OneHom.coe_mk] at this
    exact this
  have hN_eq : (N.toSubgroup : Set G) = ψ.hom '' {x | (x : _).val N = 1} := by
    ext g; constructor
    · intro hg
      refine ⟨etaFn _ g, ?_, hψη g⟩
      simp only [Set.mem_setOf_eq, etaFn]
      exact (QuotientGroup.eq_one_iff g).mpr hg
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨g', rfl⟩ := hη_surj x
      rw [hψη]
      exact (QuotientGroup.eq_one_iff g').mp hx
  have hN_closed : IsClosed (N.toSubgroup : Set G) := by
    rw [hN_eq]
    exact (isClosed_singleton.preimage
      ((limitCone (diagram (GrpCat.of G))).π.app N).hom.continuous_toFun).isCompact.image
      ψ.hom.continuous_toFun |>.isClosed
  exact Subgroup.topologicalClosure_minimal N.toSubgroup le_rfl hN_closed


/--
[isClosed_finiteIndexNormal_of_bijective_abstractCompletion](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
public abbrev Ideles.isClosed_finiteIndexNormal_of_bijective_abstractCompletion := @_root_.isClosed_finiteIndexNormal_of_bijective_abstractCompletion_path


/--
[profiniteGroup_stronglyComplete_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
@[path]
private lemma profiniteGroup_stronglyComplete_iff_path
  {G : Type*}
  [Group G]
  [TopologicalSpace G]
  [IsTopologicalGroup G]
  [T2Space G]
  [IsProfiniteGroup G] :
-- imply
  IsStronglyComplete G ↔ Function.Bijective (toAbstractProfiniteCompletion G) := by
-- proof
  obtain ⟨J₀, hJ₀, F₀, ⟨eG⟩⟩ := IsProfiniteGroup.isInverseLimitOfFiniteGroups (G := G)
  haveI : CompactSpace G := eG.toHomeomorph.symm.compactSpace
  haveI : TotallyDisconnectedSpace G := eG.toHomeomorph.symm.totallyDisconnectedSpace
  constructor
  ·
    intro hsc
    constructor
    ·
      rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
      intro x hx
      by_contra hne
      obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
        isOpen_compl_singleton
        (Set.mem_compl_singleton_iff.mpr (fun h : (1 : G) = x => hne h.symm))
      haveI : Empty.Finite (G ⧸ (U : Subgroup G)) :=
        (U : Subgroup G).quotient_finite_of_isOpen U.toOpenSubgroup.isOpen'
      haveI : (U : Subgroup G).Normal := U.isNormal'
      haveI : (U : Subgroup G).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
      let N : _root_.FiniteIndexNormalSubgroup G := { toSubgroup := (U : Subgroup G) }
      have hxN : x ∈ (N : Subgroup G) := by
        rw [MonoidHom.mem_ker] at hx
        have hcomp : (toAbstractProfiniteCompletion G x).val N = 1 := by rw [hx]; rfl
        simp only [toAbstractProfiniteCompletion, MonoidHom.coe_mk, OneHom.coe_mk] at hcomp
        rwa [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hcomp
      exact absurd (hU hxN) (by simp)
    ·
      intro ⟨f, hf⟩
      have hC_nonempty : ∀ N : _root_.FiniteIndexNormalSubgroup G,
        (QuotientGroup.mk' (N : Subgroup G) ⁻¹' {f N}).Nonempty := by
        intro N
        haveI := N.isNormal'
        obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective N.toSubgroup (f N)
        exact ⟨g, Set.mem_preimage.mpr (by simp [hg])⟩
      have hC_closed : ∀ N : _root_.FiniteIndexNormalSubgroup G,
        IsClosed (QuotientGroup.mk' (N : Subgroup G) ⁻¹' {f N}) := by
        intro N
        haveI := N.isNormal'
        have hNopen : IsOpen (N.toSubgroup : Set G) := hsc N.toSubgroup N.isFiniteIndex'
        haveI : DiscreteTopology (G ⧸ N.toSubgroup) := QuotientGroup.discreteTopology hNopen
        exact IsClosed.preimage continuous_quotient_mk' isClosed_singleton
      have hC_directed : Directed (· ⊇ ·) (fun N : _root_.FiniteIndexNormalSubgroup G =>
        QuotientGroup.mk' (N : Subgroup G) ⁻¹' {f N}) := by
        intro N₁ N₂
        haveI := N₁.isNormal'
        haveI := N₂.isNormal'
        haveI := N₁.isFiniteIndex'
        haveI := N₂.isFiniteIndex'
        let N₃ : _root_.FiniteIndexNormalSubgroup G :=
          { toSubgroup := N₁.toSubgroup ⊓ N₂.toSubgroup }
        refine ⟨N₃, ?_, ?_⟩
        · intro g hg
          simp only [Set.mem_preimage, Set.mem_singleton_iff] at hg ⊢
          haveI := N₃.isNormal'
          have h13 : N₃.toSubgroup ≤ N₁.toSubgroup := inf_le_left
          rw [← hf N₃ N₁ h13, ← hg]
          simp [abstractTransitionMap]
        · intro g hg
          simp only [Set.mem_preimage, Set.mem_singleton_iff] at hg ⊢
          haveI := N₃.isNormal'
          have h23 : N₃.toSubgroup ≤ N₂.toSubgroup := inf_le_right
          rw [← hf N₃ N₂ h23, ← hg]
          simp [abstractTransitionMap]
      haveI : Nonempty (_root_.FiniteIndexNormalSubgroup G) := ⟨{ toSubgroup := ⊤ }⟩
      obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
        _ hC_directed hC_nonempty (fun N => (hC_closed N).isCompact) hC_closed
      refine ⟨g, Subtype.ext (funext fun N => ?_)⟩
      have hgN := Set.mem_iInter.mp hg N
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hgN
      simp only [toAbstractProfiniteCompletion, MonoidHom.coe_mk, OneHom.coe_mk]
      haveI := N.isNormal'
      exact hgN
  ·
    intro ⟨hinj, hsurj⟩ H hH_fi
    haveI : H.FiniteIndex := hH_fi
    haveI : H.normalCore.FiniteIndex := Subgroup.finiteIndex_normalCore H
    suffices hopen : IsOpen (H.normalCore : Set G) from
      Subgroup.isOpen_mono H.normalCore_le hopen
    haveI : H.normalCore.Normal := Subgroup.normalCore_normal H
    apply Subgroup.isOpen_of_isClosed_of_finiteIndex
    let N₀ : _root_.FiniteIndexNormalSubgroup G :=
      { toSubgroup := H.normalCore }
    exact isClosed_finiteIndexNormal_of_bijective_abstractCompletion_path G ⟨hinj, hsurj⟩ N₀


/--
[profiniteGroup_stronglyComplete_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
public abbrev Ideles.profiniteGroup_stronglyComplete_iff := @_root_.profiniteGroup_stronglyComplete_iff_path


/--
[profiniteGroup_closed_finiteIndex_isOpen](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
@[path]
private lemma profiniteGroup_closed_finiteIndex_isOpen_path
  {G : Type*}
  [Group G]
  [TopologicalSpace G]
  [IsTopologicalGroup G]
  [IsProfiniteGroup G]
  {H : Subgroup G}
  [H.FiniteIndex]
-- given
  (hcl : IsClosed (H : Set G)) :
-- imply
  IsOpen (H : Set G) :=
-- proof
  H.isOpen_of_isClosed_of_finiteIndex hcl


/--
[profiniteGroup_closed_finiteIndex_isOpen](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
public abbrev Ideles.profiniteGroup_closed_finiteIndex_isOpen := @_root_.profiniteGroup_closed_finiteIndex_isOpen_path


/--
[profiniteGroup_isCompletion_of_denseSubgroup](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
@[path]
private lemma profiniteGroup_isCompletion_of_denseSubgroup_path
  {G : Type*}
  [Group G]
  [TopologicalSpace G]
  [IsTopologicalGroup G]
  [T2Space G]
  [IsProfiniteGroup G]
  {Γ : Subgroup G}
-- given
  (hΓ : Dense (Γ : Set G)) :
-- imply
  ∃ (Ĝ : Type) (_ : Group Ĝ) (_ : TopologicalSpace Ĝ) (_ : IsProfiniteGroup Ĝ) (φ : Γ →* Ĝ) (_ : Dense (Set.range φ)), Nonempty (G ≃* Ĝ) := by
-- proof
  obtain ⟨J, hJ, F, ⟨e⟩⟩ := IsProfiniteGroup.isInverseLimitOfFiniteGroups (G := G)
  let L := ProfiniteGrp.limit (F ⋙ forget₂ FiniteGrp ProfiniteGrp)
  refine ⟨L, inferInstance, inferInstance, ⟨⟨J, hJ, F, ⟨ContinuousMulEquiv.refl L⟩⟩⟩,
    e.toMulEquiv.toMonoidHom.comp Γ.subtype, ?_, ⟨e.toMulEquiv⟩⟩
  have : Set.range (e.toMulEquiv.toMonoidHom.comp Γ.subtype) = e '' ↑Γ := by
    ext x
    simp only [Set.mem_range, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply,
      Set.mem_image, SetLike.mem_coe]
    constructor
    · rintro ⟨⟨g, hg⟩, rfl⟩; exact ⟨g, hg, rfl⟩
    · rintro ⟨g, hg, rfl⟩; exact ⟨⟨g, hg⟩, rfl⟩
  rw [this]
  exact DenseRange.dense_image e.surjective.denseRange e.continuous hΓ


/--
[profiniteGroup_isCompletion_of_denseSubgroup](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
public abbrev Ideles.profiniteGroup_isCompletion_of_denseSubgroup := @_root_.profiniteGroup_isCompletion_of_denseSubgroup_path


/--
[restrictNormalHom_surjective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
@[path]
private lemma restrictNormalHom_surjective_path
  [Field k]
  [Field K]
  [Algebra k K]
  [IsGalois k K]
  {F : IntermediateField k K}
  [Normal k F] :
-- imply
  Function.Surjective (AlgEquiv.restrictNormalHom (↥F) : (K ≃ₐ[k] K) →* (↥F ≃ₐ[k] ↥F)) :=
-- proof
  @AlgEquiv.restrictNormalHom_surjective k _ (↥F) _ _ K _ _ _ _ _ _


/--
[restrictNormalHom_surjective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
public abbrev Ideles.restrictNormalHom_surjective := @_root_.restrictNormalHom_surjective_path


/--
[fixedField_of_fixingSubgroup](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
@[path]
private lemma fixedField_of_fixingSubgroup_path
  [Field k]
  [Field K]
  [Algebra k K]
  [IsGalois k K]
  {F : IntermediateField k K} :
-- imply
  IntermediateField.fixedField F.fixingSubgroup = F :=
-- proof
  InfiniteGalois.fixedField_fixingSubgroup F


/--
[fixedField_of_fixingSubgroup](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
public abbrev Ideles.fixedField_of_fixingSubgroup := @_root_.fixedField_of_fixingSubgroup_path


/--
[fixingSubgroup_normal_of_normal](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
@[path]
private lemma fixingSubgroup_normal_of_normal_path
  [Field k]
  [Field K]
  [Algebra k K]
  [IsGalois k K]
  {F : IntermediateField k K}
  [Normal k F] :
-- imply
  F.fixingSubgroup.Normal := by
-- proof
  rw [← IntermediateField.restrictNormalHom_ker]
  exact MonoidHom.normal_ker _


/--
[fixingSubgroup_normal_of_normal](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
public abbrev Ideles.fixingSubgroup_normal_of_normal := @_root_.fixingSubgroup_normal_of_normal_path


/--
[krullTopology_nhds_one_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
@[path]
private lemma krullTopology_nhds_one_iff_path
  [Field k]
  [Field K]
  [Algebra k K]
  [IsGalois k K]
  {A : Set (K ≃ₐ[k] K)} :
-- imply
  A ∈ nhds (1 : K ≃ₐ[k] K) ↔ ∃ (E : IntermediateField k K), FiniteDimensional k E ∧ (E.fixingSubgroup : Set (K ≃ₐ[k] K)) ⊆ A :=
-- proof
  krullTopology_mem_nhds_one_iff k K A


/--
[krullTopology_nhds_one_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
public abbrev Ideles.krullTopology_nhds_one_iff := @_root_.krullTopology_nhds_one_iff_path


/--
[galoisGroup_openNormalSubgroups](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
@[path]
private lemma galoisGroup_openNormalSubgroups_path
  [Field k]
  [Field K]
  [Algebra k K]
  [IsGalois k K]
  {N : Subgroup (K ≃ₐ[k] K)} :
-- imply
  (IsOpen (N : Set (K ≃ₐ[k] K)) ∧ N.Normal) ↔ ∃ (F : IntermediateField k K), FiniteDimensional k F ∧ Normal k F ∧ N = F.fixingSubgroup := by
-- proof
  constructor
  ·
    intro ⟨hopen, hnormal⟩
    have hclosed : IsClosed (N : Set (K ≃ₐ[k] K)) := Subgroup.isClosed_of_isOpen N hopen
    let Ncl : ClosedSubgroup (K ≃ₐ[k] K) := ⟨N, hclosed⟩
    let F := IntermediateField.fixedField (N : Subgroup (K ≃ₐ[k] K))
    use F
    have hfix : F.fixingSubgroup = N := InfiniteGalois.fixingSubgroup_fixedField Ncl
    have hFinDim : FiniteDimensional k F := by
      rw [← InfiniteGalois.isOpen_iff_finite F]; rw [hfix]; exact hopen
    have hIsGalois : IsGalois k F :=
      (InfiniteGalois.normal_iff_isGalois F).mp (hfix ▸ hnormal)
    exact ⟨hFinDim, hIsGalois.to_normal, hfix.symm⟩
  ·
    intro ⟨F, hfin, hnormal, hN⟩
    subst hN
    exact ⟨IntermediateField.fixingSubgroup_isOpen F,
      (InfiniteGalois.normal_iff_isGalois F).mpr IsGalois.mk⟩


/--
[galoisGroup_openNormalSubgroups](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
public abbrev Ideles.galoisGroup_openNormalSubgroups := @_root_.galoisGroup_openNormalSubgroups_path


/--
[fundamentalTheoremInfiniteGalois](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
@[path]
private lemma fundamentalTheoremInfiniteGalois_path
  [Field k]
  [Field K]
  [Algebra k K]
  [IsGalois k K] :
-- imply
  Nonempty ((IntermediateField k K)ᵒᵈ ≃o ClosedSubgroup (K ≃ₐ[k] K)) :=
-- proof
  ⟨InfiniteGalois.IntermediateFieldEquivClosedSubgroup.dual⟩


/--
[fundamentalTheoremInfiniteGalois](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
public abbrev Ideles.fundamentalTheoremInfiniteGalois := @_root_.fundamentalTheoremInfiniteGalois_path


/--
[fixedField_finrank_eq_index](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
@[path]
private lemma fixedField_finrank_eq_index_path
  [Field k]
  [Field K]
  [Algebra k K]
  [IsGalois k K]
  {H : ClosedSubgroup (K ≃ₐ[k] K)} :
-- imply
  Module.finrank k (IntermediateField.fixedField (H : Subgroup (K ≃ₐ[k] K))) = (H : Subgroup (K ≃ₐ[k] K)).index := by
-- proof
  rw [IntermediateField.finrank_eq_fixingSubgroup_index,
    InfiniteGalois.fixingSubgroup_fixedField]


/--
[fixedField_finrank_eq_index](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
public abbrev Ideles.fixedField_finrank_eq_index := @_root_.fixedField_finrank_eq_index_path


/--
[quotient_continuousMulEquiv_fixedField](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
@[path]
private lemma quotient_continuousMulEquiv_fixedField_path
  [Field k]
  [Field K]
  [Algebra k K]
  [IsGalois k K]
  {H : ClosedSubgroup (K ≃ₐ[k] K)}
  [(H : Subgroup (K ≃ₐ[k] K)).Normal] :
-- imply
  Nonempty ((K ≃ₐ[k] K) ⧸ (H : Subgroup (K ≃ₐ[k] K)) ≃ₜ* ((IntermediateField.fixedField (H : Subgroup (K ≃ₐ[k] K))) ≃ₐ[k] (IntermediateField.fixedField (H : Subgroup (K ≃ₐ[k] K))))) := by
-- proof
  haveI hGalois : IsGalois k (IntermediateField.fixedField (H : Subgroup (K ≃ₐ[k] K))) := by
    rw [← InfiniteGalois.normal_iff_isGalois,
      InfiniteGalois.fixingSubgroup_fixedField]; infer_instance
  haveI : IsClosed (H.1 : Set (K ≃ₐ[k] K)) := H.isClosed'
  let e := InfiniteGalois.normalAutEquivQuotient H
  have hfwd : Continuous e := by
    have hqm : Topology.IsQuotientMap
      (QuotientGroup.mk : (K ≃ₐ[k] K) → (K ≃ₐ[k] K) ⧸ H.1) :=
      isQuotientMap_quotient_mk'
    rw [hqm.continuous_iff]
    show Continuous (e ∘ QuotientGroup.mk)
    have : e ∘ (QuotientGroup.mk : (K ≃ₐ[k] K) → (K ≃ₐ[k] K) ⧸ H.1) =
      AlgEquiv.restrictNormalHom (IntermediateField.fixedField H.1) := by
      funext σ
      simp only [Function.comp_apply]
      exact InfiniteGalois.normalAutEquivQuotient_apply H σ
    rw [this]
    exact InfiniteGalois.restrictNormalHom_continuous _
  have hinv : Continuous e.symm :=
    Continuous.continuous_symm_of_equiv_compact_to_t2 hfwd
  exact ⟨{ toMulEquiv := e, continuous_toFun := hfwd, continuous_invFun := hinv }⟩


/--
[quotient_continuousMulEquiv_fixedField](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
public abbrev Ideles.quotient_continuousMulEquiv_fixedField := @_root_.quotient_continuousMulEquiv_fixedField_path


/--
[isOpen_iff_finiteDimensional](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
@[path]
private lemma isOpen_iff_finiteDimensional_path
  [Field k]
  [Field K]
  [Algebra k K]
  [IsGalois k K]
  {L : IntermediateField k K} :
-- imply
  IsOpen (L.fixingSubgroup : Set (K ≃ₐ[k] K)) ↔ FiniteDimensional k L :=
-- proof
  InfiniteGalois.isOpen_iff_finite L


/--
[isOpen_iff_finiteDimensional](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
public abbrev Ideles.isOpen_iff_finiteDimensional := @_root_.isOpen_iff_finiteDimensional_path


/--
[normal_iff_isGalois](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
@[path]
private lemma normal_iff_isGalois_path
  [Field k]
  [Field K]
  [Algebra k K]
  [IsGalois k K]
  {L : IntermediateField k K} :
-- imply
  L.fixingSubgroup.Normal ↔ IsGalois k L :=
-- proof
  InfiniteGalois.normal_iff_isGalois L


/--
[normal_iff_isGalois](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
public abbrev Ideles.normal_iff_isGalois := @_root_.normal_iff_isGalois_path


/--
[closure_eq_fixingSubgroup](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
@[path]
private lemma closure_eq_fixingSubgroup_path
  [Field k]
  [Field K]
  [Algebra k K]
  [IsGalois k K]
  {H : Subgroup (K ≃ₐ[k] K)} :
-- imply
  H.topologicalClosure = (IntermediateField.fixedField H).fixingSubgroup := by
-- proof
  have h_ff_eq : IntermediateField.fixedField H.topologicalClosure =
    IntermediateField.fixedField H := by
    apply le_antisymm
    ·
      intro x hx
      rw [IntermediateField.mem_fixedField_iff] at hx ⊢
      exact fun f hf => hx f (Subgroup.le_topologicalClosure H hf)
    ·
      intro x hx
      rw [IntermediateField.mem_fixedField_iff] at hx ⊢
      intro σ hσ
      have hclosed : IsClosed {τ : K ≃ₐ[k] K | τ x = x} := by
        haveI : FiniteDimensional k (IntermediateField.adjoin k ({x} : Set K)) :=
          IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
        have hcl := Subgroup.isClosed_of_isOpen
          (IntermediateField.adjoin k ({x} : Set K)).fixingSubgroup
          (IntermediateField.fixingSubgroup_isOpen (IntermediateField.adjoin k ({x} : Set K)))
        suffices {τ : K ≃ₐ[k] K | τ x = x} =
          ((IntermediateField.adjoin k ({x} : Set K)).fixingSubgroup :
            Set (K ≃ₐ[k] K)) by
          rw [this]; exact hcl
        ext τ
        simp only [Set.mem_setOf_eq, SetLike.mem_coe,
          IntermediateField.mem_fixingSubgroup_iff]
        constructor
        · intro hτ y hy
          refine IntermediateField.adjoin_induction k
            (p := fun z _ => τ z = z) ?_ ?_ ?_ ?_ ?_ hy
          · intro z hz
            simp only [Set.mem_singleton_iff] at hz
            rw [hz, hτ]
          · intro c; exact τ.commutes c
          · intro a b _ _ ha hb; rw [map_add, ha, hb]
          · intro a _ ha; rw [map_inv₀, ha]
          · intro a b _ _ ha hb; rw [map_mul, ha, hb]
        · intro hτ
          exact hτ x (IntermediateField.subset_adjoin k _ (Set.mem_singleton x))
      exact closure_minimal (fun τ hτ => hx τ hτ) hclosed (hσ : σ ∈ closure (H : Set _))
  have hcl := H.isClosed_topologicalClosure
  let Hbar : ClosedSubgroup (K ≃ₐ[k] K) := ⟨H.topologicalClosure, hcl⟩
  have ftigt := InfiniteGalois.fixingSubgroup_fixedField Hbar
  show H.topologicalClosure = (IntermediateField.fixedField H).fixingSubgroup
  rwa [← h_ff_eq]


/--
[closure_eq_fixingSubgroup](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
public abbrev Ideles.closure_eq_fixingSubgroup := @_root_.closure_eq_fixingSubgroup_path


/--
[absoluteGaloisGroup_isProfiniteGroup](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
@[path]
private lemma absoluteGaloisGroup_isProfiniteGroup_path
  [Field k]
  [Field K]
  [Algebra k K]
  {K₀ : Type}
  [Field K₀]
  [CharZero K₀] :
-- imply
  IsProfiniteGroup (AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀) :=
-- proof
  compact_totally_disconnected_is_profinite_path _


/--
[absoluteGaloisGroup_isProfiniteGroup](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
public abbrev Ideles.absoluteGaloisGroup_isProfiniteGroup := @_root_.absoluteGaloisGroup_isProfiniteGroup_path


/--
[adeleRing_unit_fin_norm_finMulSupport](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Ideles.lean)
-/
@[path]
private lemma adeleRing_unit_fin_norm_finMulSupport_eq_path
  {K : Type*}
  [Field K]
  [NumberField K]
  {a : IdeleGroup K} :
-- imply
  (Function.mulSupport (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) => ‖(a : NumberField.AdeleRing (𝓞 K) K).2 v‖)).Finite := by
-- proof
  apply Ideles.adeleRing_unit_fin_norm_finMulSupport K a


-- created on 2026-10-23
-- updated on 2026-12-30