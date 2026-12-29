module
public import Mathlib
public import Syntax.Term.Pow_Prod
public import Theorem.Matrix.FactorizableTestFn
public import Abbrev.AutomorphicForm_LocalOrbitalBase
public import Lemma.AdelicLevelIntegralFiniteMem
set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open NumberField IsDedekindDomain MeasureTheory TopologicalSpace AutomorphicForm


@[expose] noncomputable section


public def AutomorphicForm.integralMatrixSet {A : Type*} (U : Set A) : Set (A ^ (2 × 2)) := {m | ∀ i j, m i j ∈ U}

public def AutomorphicForm.integralUnitsSet {A : Type*} [CommRing A] (U : Set A) : Set (GL (Fin 2) A) :=
  {g | (g : A ^ (2 × 2)) ∈ integralMatrixSet U ∧
    ((g⁻¹ : GL (Fin 2) A) : A ^ (2 × 2)) ∈ integralMatrixSet U}

public def AutomorphicForm.IsLocalTestFn (K : Type*) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) (fv : GL (Fin 2) (v.adicCompletion K) → ℂ) : Prop :=
  IsLocallyConstant fv ∧ HasCompactSupport fv

public def AutomorphicForm.localAt (K : Type*) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) : GL (Fin 2) (AdeleRing (𝓞 K) K) →* GL (Fin 2) (v.adicCompletion K) :=
  (AdelicLevel.finComponent (𝓞 K) K v).comp (AdelicLevel.glFin (𝓞 K) K)

public def AutomorphicForm.localIntegralSet (K : Type*) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) : Set (GL (Fin 2) (v.adicCompletion K)) :=
  integralUnitsSet (v.adicCompletionIntegers K : Set (v.adicCompletion K))

@[reducible]
public def AutomorphicForm.localGLBorel (K : Type*) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) :
  MeasurableSpace (GL (Fin 2) (v.adicCompletion K)) := borel _

@[reducible]
public def AutomorphicForm.localCentralizerBorel (K : Type*) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) (γ : GL (Fin 2) (v.adicCompletion K)) :
  MeasurableSpace (localCentralizer K v γ) := borel _

public def AutomorphicForm.localIntegralCompacts
  (K : Type*) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) :
    PositiveCompacts (GL (Fin 2) (v.adicCompletion K)) where
  carrier := localIntegralSet K v
  isCompact' := by
    have hU : IsCompact (v.adicCompletionIntegers K : Set (v.adicCompletion K)) :=
      isCompact_iff_compactSpace.2 (AdelicHaar.compactSpace_adicCompletionIntegers (𝓞 K) K v)
    have hmat : IsCompact (integralMatrixSet (v.adicCompletionIntegers K : Set (v.adicCompletion K))) := by
      have hpre : integralMatrixSet (v.adicCompletionIntegers K : Set (v.adicCompletion K)) =
          Set.pi Set.univ (fun _ : Fin 2 =>
            Set.pi Set.univ fun _ : Fin 2 => (v.adicCompletionIntegers K : Set (v.adicCompletion K))) := by
        ext m
        exact ⟨fun h i _ j _ => h i j, fun h i j => h i (Set.mem_univ _) j (Set.mem_univ _)⟩
      rw [hpre]
      exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => hU
    have hpre : integralUnitsSet (v.adicCompletionIntegers K : Set (v.adicCompletion K)) =
        Units.embedProduct (v.adicCompletion K ^ (2 × 2)) ⁻¹'
          (integralMatrixSet (v.adicCompletionIntegers K : Set (v.adicCompletion K)) ×ˢ
            Set.image MulOpposite.op (integralMatrixSet (v.adicCompletionIntegers K : Set (v.adicCompletion K)))) := by
      ext g
      simp only [integralUnitsSet, Set.mem_ofPred_eq, Set.mem_preimage, Units.embedProduct_apply,
        Set.mem_prod, Set.mem_image]
      constructor
      ·
        rintro ⟨h1, h2⟩
        exact ⟨h1, _, h2, rfl⟩
      ·
        rintro ⟨h1, m, hm, hm'⟩
        refine ⟨h1, ?_⟩
        have : m = ((g⁻¹ : GL (Fin 2) (v.adicCompletion K)) :
            v.adicCompletion K ^ (2 × 2)) := MulOpposite.op_injective hm'
        rwa [this] at hm
    rw [localIntegralSet]
    change IsCompact (integralUnitsSet (v.adicCompletionIntegers K : Set (v.adicCompletion K)))
    simpa only [hpre] using Units.isClosedEmbedding_embedProduct.isCompact_preimage
      (hmat.prod (hmat.image MulOpposite.continuous_op))
  interior_nonempty' := by
    have hopen : IsOpen (localIntegralSet K v) := by
      rw [localIntegralSet]
      change IsOpen (integralUnitsSet (v.adicCompletionIntegers K : Set (v.adicCompletion K)))
      have hmat : IsOpen (integralMatrixSet (v.adicCompletionIntegers K : Set (v.adicCompletion K))) := by
        have hop : IsOpen (v.adicCompletionIntegers K : Set (v.adicCompletion K)) :=
          (AdelicHaar.fact_isOpen_adicCompletionIntegers (𝓞 K) K).out v
        have hpre : integralMatrixSet (v.adicCompletionIntegers K : Set (v.adicCompletion K)) =
            Set.pi Set.univ (fun _ : Fin 2 =>
              Set.pi Set.univ fun _ : Fin 2 => (v.adicCompletionIntegers K : Set (v.adicCompletion K))) := by
          ext m
          exact ⟨fun h i _ j _ => h i j, fun h i j => h i (Set.mem_univ _) j (Set.mem_univ _)⟩
        rw [hpre]
        exact isOpen_set_pi Set.finite_univ fun _ _ => isOpen_set_pi Set.finite_univ fun _ _ => hop
      have hpre : integralUnitsSet (v.adicCompletionIntegers K : Set (v.adicCompletion K)) =
          Units.embedProduct (v.adicCompletion K ^ (2 × 2)) ⁻¹'
            (integralMatrixSet (v.adicCompletionIntegers K : Set (v.adicCompletion K)) ×ˢ
              Set.image MulOpposite.op (integralMatrixSet (v.adicCompletionIntegers K : Set (v.adicCompletion K)))) := by
        ext g
        simp only [integralUnitsSet, Set.mem_ofPred_eq, Set.mem_preimage, Units.embedProduct_apply,
          Set.mem_prod, Set.mem_image]
        constructor
        ·
          rintro ⟨h1, h2⟩
          exact ⟨h1, _, h2, rfl⟩
        ·
          rintro ⟨h1, m, hm, hm'⟩
          refine ⟨h1, ?_⟩
          have : m = ((g⁻¹ : GL (Fin 2) (v.adicCompletion K)) :
              v.adicCompletion K ^ (2 × 2)) := MulOpposite.op_injective hm'
          rwa [this] at hm
      rw [hpre]
      exact ((hmat.prod (MulOpposite.opHomeomorph.isOpenMap _ hmat)).preimage
        Units.continuous_embedProduct)
    rw [hopen.interior_eq]
    have h0 : (0 : v.adicCompletion K) ∈ (v.adicCompletionIntegers K : Set (v.adicCompletion K)) := zero_mem _
    have h1 : (1 : v.adicCompletion K) ∈ (v.adicCompletionIntegers K : Set (v.adicCompletion K)) := one_mem _
    have hmat1 : (1 : v.adicCompletion K ^ (2 × 2)) ∈
      integralMatrixSet (v.adicCompletionIntegers K : Set (v.adicCompletion K)) := fun i j => by
      obtain h | h := eq_or_ne i j
      ·
        subst h
        simpa only [Matrix.one_apply_eq] using h1
      · simpa only [Matrix.one_apply_ne h] using h0
    refine ⟨1, ?_⟩
    refine ⟨?_, ?_⟩
    · rwa [Units.val_one]
    · rwa [inv_one, Units.val_one]


public def AutomorphicForm.localHaar
  (K : Type*) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) :
    @Measure (GL (Fin 2) (v.adicCompletion K)) (localGLBorel K v) :=
  let : MeasurableSpace (GL (Fin 2) (v.adicCompletion K)) := localGLBorel K v
  have : BorelSpace (GL (Fin 2) (v.adicCompletion K)) :=
    @BorelSpace.mk (GL (Fin 2) (v.adicCompletion K)) inferInstance (localGLBorel K v) rfl
  have : LocallyCompactSpace (GL (Fin 2) (v.adicCompletion K)) := by
    have : LocallyCompactSpace (v.adicCompletion K ^ (2 × 2)) :=
      inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → v.adicCompletion K))
    infer_instance
  Measure.haarMeasure (localIntegralCompacts K v)


public def AutomorphicForm.IsSectionFn (K : Type*) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) (γ : GL (Fin 2) (v.adicCompletion K))
  (τ : @Measure (localCentralizer K v γ) (localCentralizerBorel K v γ))
    (fv : GL (Fin 2) (v.adicCompletion K) → ℂ) (w : GL (Fin 2) (v.adicCompletion K) → ℝ) : Prop :=
  let := localGLBorel K v
  let := localCentralizerBorel K v γ
  (∀ x, 0 ≤ w x) ∧ Measurable w ∧ HasCompactSupport w ∧
    ∀ x, fv (x⁻¹ * γ * x) ≠ 0 → ∫ t : localCentralizer K v γ, w (t * x) ∂τ = 1

public def AutomorphicForm.IsOrbitalIntegral (K : Type*) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) (γ : GL (Fin 2) (v.adicCompletion K))
  (τ : @Measure (localCentralizer K v γ) (localCentralizerBorel K v γ))
    (fv : GL (Fin 2) (v.adicCompletion K) → ℂ) (I : ℂ) : Prop :=
  let := localGLBorel K v
  ∃ w : GL (Fin 2) (v.adicCompletion K) → ℝ, IsSectionFn K v γ τ fv w ∧
    I = ∫ x, fv (x⁻¹ * γ * x) * (w x : ℂ) ∂(localHaar K v)

public def AutomorphicForm.unitFinSet (K : Type) [Field K] [NumberField K] : Set (GL (Fin 2) (FiniteAdeleRing (𝓞 K) K)) :=
  {h | ∀ v : HeightOneSpectrum (𝓞 K), AdelicLevel.finComponent (𝓞 K) K v h ∈ localIntegralSet K v}

public def AutomorphicForm.IsBiInvariantUnder (K : Type) [Field K] [NumberField K] (U : Subgroup (GL (Fin 2) (AdeleRing (𝓞 K) K)))
  (f : GL (Fin 2) (AdeleRing (𝓞 K) K) → ℂ) : Prop :=
  ∀ u ∈ U, ∀ g, f (u * g) = f g ∧ f (g * u) = f g

public def AutomorphicForm.IsUnitFactorizableAt (K : Type) [Field K] [NumberField K] (U : Subgroup (GL (Fin 2) (AdeleRing (𝓞 K) K)))
  (S : Finset (HeightOneSpectrum (𝓞 K))) (f : GL (Fin 2) (AdeleRing (𝓞 K) K) → ℂ) : Prop :=
  IsBiInvariantUnder K U f ∧
  ∃ fa : GL (Fin 2) (InfiniteAdeleRing K) → ℂ,
  ∃ ff : GL (Fin 2) (FiniteAdeleRing (𝓞 K) K) → ℂ,
  ∃ fS : ∀ v : HeightOneSpectrum (𝓞 K), GL (Fin 2) (v.adicCompletion K) → ℂ,
    IsArchTestFactor K fa ∧ IsFinTestFactor K ff ∧ (∀ v ∈ S, IsLocalTestFn K v (fS v)) ∧
    (∀ h : GL (Fin 2) (FiniteAdeleRing (𝓞 K) K),
      (∀ v ∉ S, AdelicLevel.finComponent (𝓞 K) K v h ∈ localIntegralSet K v) →
        ff h = ∏ v ∈ S, fS v (AdelicLevel.finComponent (𝓞 K) K v h)) ∧
    (∀ h : GL (Fin 2) (FiniteAdeleRing (𝓞 K) K),
      (∃ v ∉ S, AdelicLevel.finComponent (𝓞 K) K v h ∉ localIntegralSet K v) → ff h = 0) ∧
    ∀ g, f g = fa (AdelicLevel.glArch (𝓞 K) K g) * ff (AdelicLevel.glFin (𝓞 K) K g)

public def AutomorphicForm.IsIntegralLevel (K : Type) [Field K] [NumberField K] (U : Subgroup (GL (Fin 2) (AdeleRing (𝓞 K) K))) : Prop :=
  ∀ u ∈ U, AdelicLevel.glArch (𝓞 K) K u = 1 ∧
    AdelicLevel.glFin (𝓞 K) K u ∈ AdelicLevel.finiteIntegralGL2 (𝓞 K) K

public def AutomorphicForm.IsRegularSemisimple {A : Type*} [CommRing A] (g : GL (Fin 2) A) : Prop :=
  IsUnit (Matrix.trace (g : A ^ (2 × 2)) ^ 2 - 4 * Matrix.det (g : A ^ (2 × 2)))

@[path]
private lemma main :
-- imply
  ∀ {A : Type*} (U : Set A),
    AutomorphicForm.integralMatrixSet U =
      Set.pi Set.univ fun _ : Fin 2 => Set.pi Set.univ fun _ : Fin 2 => U := by
-- proof
  intro A U
  ext m
  exact ⟨fun h i _ j _ => h i j, fun h i j => h i (Set.mem_univ _) j (Set.mem_univ _)⟩

public abbrev AutomorphicForm.integralMatrixSet_eq_pi {A : Type*} (U : Set A) :
  AutomorphicForm.integralMatrixSet U =
      Set.pi Set.univ fun _ : Fin 2 => Set.pi Set.univ fun _ : Fin 2 => U :=
  main U

public abbrev AutomorphicForm.isCompact_integralMatrixSet {A : Type*} [TopologicalSpace A] {U : Set A} (hU : IsCompact U) :
  IsCompact (integralMatrixSet U) := by
  rw [integralMatrixSet_eq_pi]
  exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => hU

public abbrev AutomorphicForm.isOpen_integralMatrixSet {A : Type*} [TopologicalSpace A] {U : Set A} (hU : IsOpen U) : IsOpen (integralMatrixSet U) := by
  rw [integralMatrixSet_eq_pi]
  exact isOpen_set_pi Set.finite_univ fun _ _ => isOpen_set_pi Set.finite_univ fun _ _ => hU

public abbrev AutomorphicForm.mem_integralUnitsSet {A : Type*} [CommRing A] {U : Set A} {g : GL (Fin 2) A} :
  g ∈ integralUnitsSet U ↔ (∀ i j, (g : A ^ (2 × 2)) i j ∈ U) ∧
      ∀ i j, ((g⁻¹ : GL (Fin 2) A) : A ^ (2 × 2)) i j ∈ U :=
  Iff.rfl

public abbrev AutomorphicForm.one_mem_integralUnitsSet {A : Type*} [CommRing A] {U : Set A} (h0 : (0 : A) ∈ U) (h1 : (1 : A) ∈ U) :
  (1 : GL (Fin 2) A) ∈ integralUnitsSet U := by
  have hmat : (1 : A ^ (2 × 2)) ∈ integralMatrixSet U := fun i j => by
    if h : i = j then
      subst h
      simpa only [Matrix.one_apply_eq] using h1
    else
      simpa only [Matrix.one_apply_ne h] using h0
  refine ⟨?_, ?_⟩
  · rwa [Units.val_one]
  · rwa [inv_one, Units.val_one]

public abbrev AutomorphicForm.integralUnitsSet_eq_preimage {A : Type*} [CommRing A] (U : Set A) :
  integralUnitsSet U = Units.embedProduct (A ^ (2 × 2)) ⁻¹'
    (integralMatrixSet U ×ˢ Set.image MulOpposite.op (integralMatrixSet U)) := by
  ext g
  simp only [integralUnitsSet, Set.mem_ofPred_eq, Set.mem_preimage, Units.embedProduct_apply,
    Set.mem_prod, Set.mem_image]
  constructor
  ·
    rintro ⟨h1, h2⟩
    exact ⟨h1, _, h2, rfl⟩
  ·
    rintro ⟨h1, m, hm, hm'⟩
    refine ⟨h1, ?_⟩
    have : m = ((g⁻¹ : GL (Fin 2) A) : A ^ (2 × 2)) := MulOpposite.op_injective hm'
    rwa [this] at hm

public abbrev AutomorphicForm.isCompact_integralUnitsSet {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [T2Space A] {U : Set A}
  (hU : IsCompact U) :
    IsCompact (integralUnitsSet U) := by
  simpa only [integralUnitsSet_eq_preimage] using
    Units.isClosedEmbedding_embedProduct.isCompact_preimage
      ((isCompact_integralMatrixSet hU).prod
        ((isCompact_integralMatrixSet hU).image MulOpposite.continuous_op))

public abbrev AutomorphicForm.isOpen_integralUnitsSet {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [T2Space A] {U : Set A}
  (hU : IsOpen U) : IsOpen (integralUnitsSet U) := by
  rw [integralUnitsSet_eq_preimage]
  exact ((isOpen_integralMatrixSet hU).prod
    (MulOpposite.opHomeomorph.isOpenMap _ (isOpen_integralMatrixSet hU))).preimage
    Units.continuous_embedProduct

public abbrev AutomorphicForm.isLocalTestFn_zero (K : Type*) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) : IsLocalTestFn K v (fun _ => 0) :=
  ⟨IsLocallyConstant.const 0, HasCompactSupport.zero⟩

public abbrev AutomorphicForm.continuous_localAt (K : Type*) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) : Continuous (localAt K v) :=
  (AdelicLevel.continuous_finComponent (𝓞 K) K v).comp (AdelicLevel.continuous_glFin (𝓞 K) K)

public abbrev AutomorphicForm.mem_localIntegralSet (K : Type*) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) {g : GL (Fin 2) (v.adicCompletion K)} :
  g ∈ localIntegralSet K v ↔
      (∀ i j, (g : v.adicCompletion K ^ (2 × 2)) i j ∈ v.adicCompletionIntegers K) ∧
      ∀ i j, ((g⁻¹ : GL (Fin 2) (v.adicCompletion K)) : v.adicCompletion K ^ (2 × 2)) i j
        ∈ v.adicCompletionIntegers K :=
  Iff.rfl

public abbrev AutomorphicForm.one_mem_localIntegralSet (K : Type*) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) : (1 : GL (Fin 2) (v.adicCompletion K)) ∈ localIntegralSet K v :=
  one_mem_integralUnitsSet (zero_mem _) (one_mem _)

public abbrev AutomorphicForm.isCompact_localIntegralSet (K : Type*) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) : IsCompact (localIntegralSet K v) :=
  isCompact_integralUnitsSet
    (isCompact_iff_compactSpace.2 (AdelicHaar.compactSpace_adicCompletionIntegers (𝓞 K) K v))

public abbrev AutomorphicForm.isOpen_localIntegralSet (K : Type*) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) : IsOpen (localIntegralSet K v) :=
  isOpen_integralUnitsSet ((AdelicHaar.fact_isOpen_adicCompletionIntegers (𝓞 K) K).out v)

public abbrev AutomorphicForm.coe_localIntegralCompacts (K : Type*) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) :
  (localIntegralCompacts K v : Set (GL (Fin 2) (v.adicCompletion K))) = localIntegralSet K v :=
  rfl

public abbrev AutomorphicForm.isLocallyConstant_indicator_one {X : Type*} [TopologicalSpace X] {U : Set X}
  (hU : IsOpen U) (hU' : IsClosed U) : IsLocallyConstant (U.indicator fun _ => (1 : ℂ)) := by
  intro s
  if h1 : (1 : ℂ) ∈ s then
    if h0 : (0 : ℂ) ∈ s then
      have : U.indicator (fun _ => (1 : ℂ)) ⁻¹' s = Set.univ := by
        ext x; by_cases hx : x ∈ U <;> simp [hx, h1, h0]
      simpa only [this] using isOpen_univ
    else
      have : U.indicator (fun _ => (1 : ℂ)) ⁻¹' s = U := by
        ext x; by_cases hx : x ∈ U <;> simp [hx, h1, h0]
      simpa only [this] using hU
  else
    if h0 : (0 : ℂ) ∈ s then
      have : U.indicator (fun _ => (1 : ℂ)) ⁻¹' s = Uᶜ := by
        ext x; by_cases hx : x ∈ U <;> simp [hx, h1, h0]
      simpa only [this] using hU'.isOpen_compl
    else
      have : U.indicator (fun _ => (1 : ℂ)) ⁻¹' s = ∅ := by
        ext x; by_cases hx : x ∈ U <;> simp [hx, h1, h0]
      simpa only [this] using isOpen_empty

public abbrev AutomorphicForm.isLocalTestFn_indicator_localIntegralSet (K : Type*) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) :
  IsLocalTestFn K v ((localIntegralSet K v).indicator fun _ => (1 : ℂ)) :=
  ⟨isLocallyConstant_indicator_one (isOpen_localIntegralSet K v)
      (isCompact_localIntegralSet K v).isClosed,
    HasCompactSupport.intro (isCompact_localIntegralSet K v) fun _ hg => by simp [hg]⟩

public abbrev AutomorphicForm.borelSpace_localGLBorel (K : Type*) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) :
  @BorelSpace (GL (Fin 2) (v.adicCompletion K)) inferInstance (localGLBorel K v) :=
  @BorelSpace.mk (GL (Fin 2) (v.adicCompletion K)) inferInstance (localGLBorel K v) rfl

public abbrev AutomorphicForm.locallyCompactSpace_matrix_adicCompletion (K : Type*) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) :
  LocallyCompactSpace (v.adicCompletion K ^ (2 × 2)) :=
  inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → v.adicCompletion K))

public abbrev AutomorphicForm.locallyCompactSpace_localGL (K : Type*) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) : LocallyCompactSpace (GL (Fin 2) (v.adicCompletion K)) := by
  have := locallyCompactSpace_matrix_adicCompletion K v
  infer_instance

public abbrev AutomorphicForm.isHaarMeasure_localHaar (K : Type*) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) :
  @Measure.IsHaarMeasure (GL (Fin 2) (v.adicCompletion K)) inferInstance inferInstance (localGLBorel K v) (localHaar K v) := by
  let : MeasurableSpace (GL (Fin 2) (v.adicCompletion K)) := localGLBorel K v
  have : BorelSpace (GL (Fin 2) (v.adicCompletion K)) := borelSpace_localGLBorel K v
  have : LocallyCompactSpace (GL (Fin 2) (v.adicCompletion K)) := locallyCompactSpace_localGL K v
  exact Measure.isHaarMeasure_haarMeasure _

public abbrev AutomorphicForm.localHaar_localIntegralSet (K : Type*) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) : localHaar K v (localIntegralSet K v) = 1 := by
  let : MeasurableSpace (GL (Fin 2) (v.adicCompletion K)) := localGLBorel K v
  have : BorelSpace (GL (Fin 2) (v.adicCompletion K)) := borelSpace_localGLBorel K v
  have : LocallyCompactSpace (GL (Fin 2) (v.adicCompletion K)) := locallyCompactSpace_localGL K v
  exact Measure.haarMeasure_self

public abbrev AutomorphicForm.isSectionFn_zero (K : Type*) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) (γ : GL (Fin 2) (v.adicCompletion K))
  (τ : @Measure (localCentralizer K v γ) (localCentralizerBorel K v γ)) :
    IsSectionFn K v γ τ (fun _ => 0) (fun _ => 0) :=
  ⟨fun _ => le_rfl, measurable_const, HasCompactSupport.zero, fun _ h => absurd rfl h⟩

public abbrev AutomorphicForm.isOrbitalIntegral_zero (K : Type*) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) (γ : GL (Fin 2) (v.adicCompletion K))
  (τ : @Measure (localCentralizer K v γ) (localCentralizerBorel K v γ)) :
    IsOrbitalIntegral K v γ τ (fun _ => 0) 0 :=
  ⟨fun _ => 0, isSectionFn_zero K v γ τ, by simp⟩

public abbrev AutomorphicForm.not_isOrbitalIntegral_zero_one (K : Type*) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) (γ : GL (Fin 2) (v.adicCompletion K))
  (τ : @Measure (localCentralizer K v γ) (localCentralizerBorel K v γ)) :
    ¬ IsOrbitalIntegral K v γ τ (fun _ => 0) 1 := by
  rintro ⟨w, -, h⟩
  simp at h

public abbrev AutomorphicForm.unitFinSet_eq (K : Type) [Field K] [NumberField K] :
  unitFinSet K = integralUnitsSet (AdelicLevel.integralFiniteAdeles (𝓞 K) K) := by
  ext h
  simp only [unitFinSet, Set.mem_ofPred_eq, mem_localIntegralSet, mem_integralUnitsSet,
    NumberField.AdelicLevel.integralFiniteAdeles_mem_iff, ← map_inv, AdelicLevel.finComponent_apply]
  exact ⟨fun H => ⟨fun i j v => (H v).1 i j, fun i j v => (H v).2 i j⟩,
    fun H v => ⟨fun i j => H.1 i j v, fun i j => H.2 i j v⟩⟩

public abbrev AutomorphicForm.one_mem_unitFinSet (K : Type) [Field K] [NumberField K] : (1 : GL (Fin 2) (FiniteAdeleRing (𝓞 K) K)) ∈ unitFinSet K :=
  fun v => by rw [map_one]; exact one_mem_localIntegralSet K v

public abbrev AutomorphicForm.isCompact_unitFinSet (K : Type) [Field K] [NumberField K] : IsCompact (unitFinSet K) := by
  rw [unitFinSet_eq]
  exact isCompact_integralUnitsSet (AdelicLevel.isCompact_integralFiniteAdeles (𝓞 K) K)

public abbrev AutomorphicForm.isOpen_unitFinSet (K : Type) [Field K] [NumberField K] : IsOpen (unitFinSet K) := by
  rw [unitFinSet_eq]
  exact isOpen_integralUnitsSet (AdelicLevel.isOpen_integralFiniteAdeles (𝓞 K) K)

public abbrev AutomorphicForm.isFinTestFactor_indicator_unitFinSet (K : Type) [Field K] [NumberField K] :
  IsFinTestFactor K ((unitFinSet K).indicator fun _ => (1 : ℂ)) :=
  ⟨isLocallyConstant_indicator_one (isOpen_unitFinSet K) (isCompact_unitFinSet K).isClosed,
    HasCompactSupport.intro (isCompact_unitFinSet K) fun _ hg => by simp [hg]⟩

public abbrev AutomorphicForm.unitFinSet_eq_finiteIntegralGL2 (K : Type) [Field K] [NumberField K] :
  unitFinSet K = (AdelicLevel.finiteIntegralGL2 (𝓞 K) K : Set (GL (Fin 2) (FiniteAdeleRing (𝓞 K) K))) := by
  ext h
  simp [integralUnitsSet, integralMatrixSet, unitFinSet_eq, SetLike.mem_coe,
    AdelicLevel.mem_finiteIntegralGL2_iff]

public abbrev AutomorphicForm.indicator_unitFinSet_mul_left (K : Type) [Field K] [NumberField K] {u : GL (Fin 2) (FiniteAdeleRing (𝓞 K) K)}
  (hu : u ∈ AdelicLevel.finiteIntegralGL2 (𝓞 K) K) (x : GL (Fin 2) (FiniteAdeleRing (𝓞 K) K)) :
    (unitFinSet K).indicator (fun _ => (1 : ℂ)) (u * x) =
      (unitFinSet K).indicator (fun _ => (1 : ℂ)) x := by
  have key : u * x ∈ unitFinSet K ↔ x ∈ unitFinSet K := by
    rw [unitFinSet_eq_finiteIntegralGL2, SetLike.mem_coe, SetLike.mem_coe]
    exact Subgroup.mul_mem_cancel_left _ hu
  if hx : x ∈ unitFinSet K then
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem (key.2 hx)]
  else
    rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun h => hx (key.1 h))]

public abbrev AutomorphicForm.indicator_unitFinSet_mul_right (K : Type) [Field K] [NumberField K] {u : GL (Fin 2) (FiniteAdeleRing (𝓞 K) K)}
  (hu : u ∈ AdelicLevel.finiteIntegralGL2 (𝓞 K) K) (x : GL (Fin 2) (FiniteAdeleRing (𝓞 K) K)) :
    (unitFinSet K).indicator (fun _ => (1 : ℂ)) (x * u) =
      (unitFinSet K).indicator (fun _ => (1 : ℂ)) x := by
  have key : x * u ∈ unitFinSet K ↔ x ∈ unitFinSet K := by
    rw [unitFinSet_eq_finiteIntegralGL2, SetLike.mem_coe, SetLike.mem_coe]
    exact Subgroup.mul_mem_cancel_right _ hu
  if hx : x ∈ unitFinSet K then
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem (key.2 hx)]
  else
    rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun h => hx (key.1 h))]

public abbrev AutomorphicForm.IsBiInvariantUnder.mono (K : Type) [Field K] [NumberField K] {U V : Subgroup (GL (Fin 2) (AdeleRing (𝓞 K) K))} (hUV : U ≤ V)
  {f : GL (Fin 2) (AdeleRing (𝓞 K) K) → ℂ} (hf : IsBiInvariantUnder K V f) :
    IsBiInvariantUnder K U f :=
  fun u hu => hf u (hUV hu)

public abbrev AutomorphicForm.isBiInvariantUnder_bot (K : Type) [Field K] [NumberField K] (f : GL (Fin 2) (AdeleRing (𝓞 K) K) → ℂ) :
  IsBiInvariantUnder K ⊥ f := by
  intro u hu g
  rw [Subgroup.mem_bot.1 hu, one_mul, mul_one]
  exact ⟨rfl, rfl⟩

public abbrev AutomorphicForm.IsUnitFactorizableAt.mono (K : Type) [Field K] [NumberField K] {U V : Subgroup (GL (Fin 2) (AdeleRing (𝓞 K) K))} (hUV : U ≤ V)
  {S : Finset (HeightOneSpectrum (𝓞 K))} {f : GL (Fin 2) (AdeleRing (𝓞 K) K) → ℂ}
    (hf : IsUnitFactorizableAt K V S f) : IsUnitFactorizableAt K U S f :=
  ⟨hf.1.mono K hUV, hf.2⟩

public abbrev AutomorphicForm.IsUnitFactorizableAt.isBiInvariantUnder (K : Type) [Field K] [NumberField K] {U : Subgroup (GL (Fin 2) (AdeleRing (𝓞 K) K))}
  {S : Finset (HeightOneSpectrum (𝓞 K))} {f : GL (Fin 2) (AdeleRing (𝓞 K) K) → ℂ}
    (hf : IsUnitFactorizableAt K U S f) : IsBiInvariantUnder K U f :=
  hf.1

public abbrev AutomorphicForm.IsUnitFactorizableAt.isFactorizableTestFn (K : Type) [Field K] [NumberField K] {U : Subgroup (GL (Fin 2) (AdeleRing (𝓞 K) K))}
  {S : Finset (HeightOneSpectrum (𝓞 K))} {f : GL (Fin 2) (AdeleRing (𝓞 K) K) → ℂ}
    (hf : IsUnitFactorizableAt K U S f) : IsFactorizableTestFn K f := by
  obtain ⟨-, fa, ff, _, hfa, hff, -, -, -, hf⟩ := hf
  exact ⟨fa, ff, hfa, hff, hf⟩

public abbrev AutomorphicForm.isIntegralLevel_bot (K : Type) [Field K] [NumberField K] : IsIntegralLevel K ⊥ := by
  intro u hu
  rw [Subgroup.mem_bot.1 hu, map_one, map_one]
  exact ⟨rfl, one_mem _⟩

public abbrev AutomorphicForm.isIntegralLevel_levelOne_inf_ker (K : Type) [Field K] [NumberField K] (N : Ideal (𝓞 K)) :
  IsIntegralLevel K (AdelicLevel.levelOne (𝓞 K) K N ⊓ (AdelicLevel.glArch (𝓞 K) K).ker) := by
  intro u hu
  obtain ⟨hlev, harch⟩ := Subgroup.mem_inf.1 hu
  refine ⟨MonoidHom.mem_ker.1 harch, ?_⟩
  have h0 := AdelicLevel.finiteLevelOne_le_finiteLevelZero (𝓞 K) K N (AdelicLevel.mem_levelOne_iff.1 hlev)
  exact AdelicLevel.mem_finiteIntegralGL2_iff.2 ⟨h0.1.integral, h0.2.integral⟩

public abbrev AutomorphicForm.isUnitFactorizableAt_mul_indicator_unitFinSet (K : Type) [Field K] [NumberField K] {fa : GL (Fin 2) (InfiniteAdeleRing K) → ℂ}
  (hfa : IsArchTestFactor K fa) {U : Subgroup (GL (Fin 2) (AdeleRing (𝓞 K) K))}
    (hU : IsIntegralLevel K U) (S : Finset (HeightOneSpectrum (𝓞 K))) :
    IsUnitFactorizableAt K U S fun g =>
      fa (AdelicLevel.glArch (𝓞 K) K g) * (unitFinSet K).indicator (fun _ => (1 : ℂ))
        (AdelicLevel.glFin (𝓞 K) K g) := by
  refine ⟨fun u hu g => ?_, fa, (unitFinSet K).indicator fun _ => (1 : ℂ),
    fun v => (localIntegralSet K v).indicator fun _ => (1 : ℂ), hfa,
    isFinTestFactor_indicator_unitFinSet K, fun v _ => isLocalTestFn_indicator_localIntegralSet K v,
    fun h hS => ?_, fun h hS => ?_, fun _ => rfl⟩
  ·
    obtain ⟨hu1, hu2⟩ := hU u hu
    constructor
    ·
      dsimp only
      rw [map_mul, map_mul, hu1, one_mul, indicator_unitFinSet_mul_left K hu2]
    ·
      dsimp only
      rw [map_mul, map_mul, hu1, mul_one, indicator_unitFinSet_mul_right K hu2]
  · if hall : h ∈ unitFinSet K then
      rw [Set.indicator_of_mem hall]
      exact Eq.symm (Finset.prod_eq_one fun v _ => Set.indicator_of_mem (hall v) _)
    else
      rw [Set.indicator_of_notMem hall]
      obtain ⟨v, hv⟩ : ∃ v, AdelicLevel.finComponent (𝓞 K) K v h ∉ localIntegralSet K v := by
        by_contra hcon
        exact hall fun v => by_contra fun hv => hcon ⟨v, hv⟩
      apply Eq.symm
      refine Finset.prod_eq_zero (i := v) ?_ (Set.indicator_of_notMem hv _)
      by_contra hvS
      exact hv (hS v hvS)
  ·
    obtain ⟨v, -, hv⟩ := hS
    exact Set.indicator_of_notMem (fun hall : h ∈ unitFinSet K => hv (hall v)) _

public abbrev AutomorphicForm.isUnitFactorizableAt_zero (K : Type) [Field K] [NumberField K] (U : Subgroup (GL (Fin 2) (AdeleRing (𝓞 K) K)))
  (S : Finset (HeightOneSpectrum (𝓞 K))) : IsUnitFactorizableAt K U S fun _ => 0 := by
  refine ⟨fun _ _ _ => ⟨rfl, rfl⟩, ?_⟩
  simpa using
    (isUnitFactorizableAt_mul_indicator_unitFinSet K (isArchTestFactor_zero K) (isIntegralLevel_bot K) S).2

public abbrev AutomorphicForm.isRegularSemisimple_iff {A : Type*} [CommRing A] (g : GL (Fin 2) A) :
  IsRegularSemisimple g ↔
      IsUnit (Matrix.trace (g : A ^ (2 × 2)) ^ 2 - 4 * Matrix.det (g : A ^ (2 × 2))) :=
  Iff.rfl

public abbrev AutomorphicForm.isRegularSemisimple_iff_ne_zero {A : Type*} [CommRing A] {F : Type*} [Field F] (g : GL (Fin 2) F) :
  IsRegularSemisimple g ↔
      Matrix.trace (g : F ^ (2 × 2)) ^ 2 - 4 * Matrix.det (g : F ^ (2 × 2)) ≠ 0 :=
  isUnit_iff_ne_zero

public abbrev AutomorphicForm.IsRegularSemisimple.conj {A : Type*} [CommRing A] {g : GL (Fin 2) A} (hg : IsRegularSemisimple g) (x : GL (Fin 2) A) :
  IsRegularSemisimple (x⁻¹ * g * x) := by
  unfold IsRegularSemisimple at hg ⊢
  have htr : Matrix.trace ((x⁻¹ * g * x : GL (Fin 2) A) : A ^ (2 × 2)) =
      Matrix.trace (g : A ^ (2 × 2)) := by
    rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_cycle, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, Matrix.one_mul]
  have hdet : Matrix.det ((x⁻¹ * g * x : GL (Fin 2) A) : A ^ (2 × 2)) =
      Matrix.det (g : A ^ (2 × 2)) := by
    rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, mul_comm, ← mul_assoc,
      ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one, one_mul]
  rwa [htr, hdet]


-- created on 2026-12-21
-- updated on 2026-12-28
