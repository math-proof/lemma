module
public import Initialize.Tactic.Attr.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ImplicitContDiff
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open scoped Topology


/--
[localGraph_splitEquiv](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Geometry/Manifold/LocalGraph.lean)

dimensions match.
-/
@[path]
private lemma localGraph_splitEquiv_aux
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {A : E →L[ℝ] F}
-- given
  (h_A : Function.Surjective A)
  (h_dim : Module.finrank ℝ E = Module.finrank ℝ G + Module.finrank ℝ F) :
-- imply
  ∃ e : E ≃L[ℝ] G × F, ∀ x, (e x).2 = A x := by
-- proof
  let K := LinearMap.ker (A : E →ₗ[ℝ] F)
  obtain ⟨K', hKK'⟩ := K.exists_isCompl
  let P : E →L[ℝ] K := (K.projectionOnto K' hKK').toContinuousLinearMap
  have hdimK : Module.finrank ℝ K = Module.finrank ℝ G := by
    have h := LinearMap.finrank_range_add_finrank_ker (A : E →ₗ[ℝ] F)
    rw [LinearMap.range_eq_top.mpr h_A] at h
    simp only [finrank_top] at h
    change Module.finrank ℝ F + Module.finrank ℝ K = Module.finrank ℝ E at h
    omega
  let i : K ≃L[ℝ] G := ContinuousLinearEquiv.ofFinrankEq hdimK
  let T : E →L[ℝ] G × F := ((i : K →L[ℝ] G).comp P).prod A
  have hTinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hAx : A x = 0 := congrArg Prod.snd hx
    have hxK : x ∈ K := by
      change A x = 0
      exact hAx
    have hPzero : P x = 0 := by
      apply i.injective
      simpa [T] using congrArg Prod.fst hx
    have hPid : P x = ⟨x, hxK⟩ := by
      simpa [P] using K.projectionOnto_apply_left hKK' ⟨x, hxK⟩
    rw [hPzero] at hPid
    simpa using congrArg Subtype.val hPid.symm
  have hdim' : Module.finrank ℝ E = Module.finrank ℝ (G × F) := by
    simpa only [Module.finrank_prod] using h_dim
  let e :=
    (LinearMap.linearEquivOfInjective (T : E →ₗ[ℝ] G × F) hTinj hdim').toContinuousLinearEquiv
  refine ⟨e, ?_⟩
  intro x
  rfl

/--
[exists_localGraph_of_surjective_fderiv](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Geometry/Manifold/LocalGraph.lean)

graphs at points where its derivative is surjective.
-/
@[path]
private lemma main
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {f : E → F}
  {x₀ : E}
-- given
  (h_dim : Module.finrank ℝ E = Module.finrank ℝ G + Module.finrank ℝ F)
  (h_f : ContDiff ℝ 1 f)
  (h_reg : Function.Surjective (fderiv ℝ f x₀)) :
-- imply
  ∃ e : E ≃L[ℝ] G × F, ∃ U : Set G, ∃ _ : U ∈ 𝓝 (e x₀).1,
    ∃ g : G → F, ContDiffOn ℝ 1 g U ∧ ∃ V ∈ 𝓝 x₀, V ∩ f ⁻¹' {f x₀} =
      V ∩ e ⁻¹' {p : G × F | p.1 ∈ U ∧ p.2 = g p.1} := by
-- proof
  obtain ⟨e, he⟩ := localGraph_splitEquiv_aux h_reg h_dim
  let F' : G × F → F := f ∘ e.symm
  let z₀ : G × F := e x₀
  have hF' : ContDiff ℝ 1 F' := h_f.comp e.symm.contDiff
  have hF'At : ContDiffAt ℝ 1 F' z₀ := hF'.contDiffAt
  have hpartial :
    (fderiv ℝ F' z₀).comp (ContinuousLinearMap.inr ℝ G F) = ContinuousLinearMap.id ℝ F := by
    ext y
    simpa [F', z₀, ContinuousLinearEquiv.comp_right_fderiv] using
      (he (e.symm (0, y))).symm
  have hInv :
    ((fderiv ℝ F' z₀).comp (ContinuousLinearMap.inr ℝ G F)).IsInvertible := by
    rw [hpartial]
    exact ⟨ContinuousLinearEquiv.refl ℝ F, rfl⟩
  let g : G → F := hF'At.implicitFunction (by simp) hInv
  have hiff : ∀ᶠ p in 𝓝 z₀, F' p = F' z₀ ↔ g p.1 = p.2 := by
    simpa [g] using hF'At.eventually_apply_eq_iff_implicitFunction (by simp) hInv
  have hgAt : ContDiffAt ℝ 1 g z₀.1 := by
    simpa [g] using hF'At.contDiffAt_implicitFunction (by simp) hInv
  obtain ⟨U, hU, hgU⟩ := hgAt.contDiffOn (m := 1) le_rfl (by simp)
  have hUfst : ∀ᶠ p in 𝓝 z₀, p.1 ∈ U :=
    continuousAt_fst.preimage_mem_nhds hU
  let W := {p : G × F | (F' p = F' z₀ ↔ g p.1 = p.2) ∧ p.1 ∈ U}
  have hW : W ∈ 𝓝 z₀ := by
    exact hiff.and hUfst
  let V := e ⁻¹' W
  have hV : V ∈ 𝓝 x₀ := by
    exact e.continuous.continuousAt.preimage_mem_nhds (by simpa [z₀] using hW)
  refine ⟨e, U, hU, g, hgU, V, hV, ?_⟩
  ext x
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
    Set.mem_ofPred_eq]
  constructor
  ·
    rintro ⟨hxV, hfx⟩
    have hxW : (F' (e x) = F' z₀ ↔ g (e x).1 = (e x).2) ∧ (e x).1 ∈ U := by
      simpa [V, W] using hxV
    refine ⟨hxV, hxW.2, ?_⟩
    exact (hxW.1.mp (by simpa [F', z₀] using hfx)).symm
  ·
    rintro ⟨hxV, hxU, hxg⟩
    have : (F' (e x) = F' z₀ ↔ g (e x).1 = (e x).2) ∧ (e x).1 ∈ U := by
      simpa [V, W] using hxV
    refine ⟨hxV, ?_⟩
    simpa [F', z₀] using this.1.mpr hxg.symm

/--
[regularLevelSet_localGraph](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Geometry/Manifold/LocalGraph.lean)
-/
@[path]
private lemma regularLevelSet_localGraph_aux
  {k m : ℕ}
  {f : EuclideanSpace ℝ (Fin (k + m)) → EuclideanSpace ℝ (Fin m)}
  {x₀ : EuclideanSpace ℝ (Fin (k + m))}
-- given
  (h_f : ContDiff ℝ 1 f)
  (h_reg : Function.Surjective (fderiv ℝ f x₀)) :
-- imply
  ∃ e : EuclideanSpace ℝ (Fin (k + m)) ≃L[ℝ]
    (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)),
    ∃ U : Set (EuclideanSpace ℝ (Fin k)), ∃ _ : U ∈ 𝓝 ((e x₀).1),
    ∃ g : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m),
    ContDiffOn ℝ 1 g U ∧ ∃ V ∈ 𝓝 x₀, V ∩ f ⁻¹' {f x₀}
    = V ∩ e ⁻¹' {p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m) |
    p.1 ∈ U ∧ p.2 = g p.1} :=
-- proof
  main (by simp only [finrank_euclideanSpace_fin]) h_f h_reg

/--
[_root_.ContDiff.exists_localGraph_of_surjective_fderiv](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Geometry/Manifold/LocalGraph.lean)
-/
@[path]
private lemma contDiff_exists_localGraph_of_surjective_fderiv_eq_aux
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {f : E → F}
  {x₀ : E}
-- given
  (h_dim : Module.finrank ℝ E = Module.finrank ℝ G + Module.finrank ℝ F)
  (h_f : ContDiff ℝ 1 f)
  (h_reg : Function.Surjective (fderiv ℝ f x₀)) :
-- imply
  ∃ e : E ≃L[ℝ] G × F, ∃ U : Set G, ∃ _ : U ∈ 𝓝 (e x₀).1,
    ∃ g : G → F, ContDiffOn ℝ 1 g U ∧ ∃ V ∈ 𝓝 x₀, V ∩ f ⁻¹' {f x₀} =
    V ∩ e ⁻¹' {p : G × F | p.1 ∈ U ∧ p.2 = g p.1} :=
-- proof
  main h_dim h_f h_reg


public abbrev MathlibExt.Geometry.Manifold.LocalGraphWanted.localGraph_splitEquiv
  {E G F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (A : E →L[ℝ] F) (hA : Function.Surjective A)
  (hdim : Module.finrank ℝ E = Module.finrank ℝ G + Module.finrank ℝ F) :
  ∃ e : E ≃L[ℝ] G × F, ∀ x, (e x).2 = A x :=
  localGraph_splitEquiv_aux hA hdim

public abbrev _root_.ContDiff.exists_localGraph_of_surjective_fderiv
  {E G F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (hdim : Module.finrank ℝ E = Module.finrank ℝ G + Module.finrank ℝ F)
  (f : E → F) (hf : ContDiff ℝ 1 f) (x₀ : E)
  (hreg : Function.Surjective (fderiv ℝ f x₀)) :
  ∃ e : E ≃L[ℝ] G × F, ∃ U : Set G, ∃ _ : U ∈ 𝓝 (e x₀).1,
    ∃ g : G → F, ContDiffOn ℝ 1 g U ∧ ∃ V ∈ 𝓝 x₀, V ∩ f ⁻¹' {f x₀} =
      V ∩ e ⁻¹' {p : G × F | p.1 ∈ U ∧ p.2 = g p.1} :=
  main (f := f) (x₀ := x₀) hdim hf hreg

public abbrev MathlibExt.Geometry.Manifold.LocalGraphWanted.regularLevelSet_localGraph
  {k m : ℕ}
  {f : EuclideanSpace ℝ (Fin (k + m)) → EuclideanSpace ℝ (Fin m)}
  {x₀ : EuclideanSpace ℝ (Fin (k + m))}
  (hf : ContDiff ℝ 1 f)
  (hreg : Function.Surjective (fderiv ℝ f x₀)) :
  ∃ e : EuclideanSpace ℝ (Fin (k + m)) ≃L[ℝ]
    (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)),
    ∃ U : Set (EuclideanSpace ℝ (Fin k)), ∃ _ : U ∈ 𝓝 ((e x₀).1),
    ∃ g : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m),
    ContDiffOn ℝ 1 g U ∧ ∃ V ∈ 𝓝 x₀, V ∩ f ⁻¹' {f x₀}
    = V ∩ e ⁻¹' {p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m) |
    p.1 ∈ U ∧ p.2 = g p.1} :=
  regularLevelSet_localGraph_aux (f := f) (x₀ := x₀) hf hreg


public abbrev ContDiff_exists_localGraph_of_surjective_fderiv_eq
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {f : E → F}
  {x₀ : E}
  (hdim : Module.finrank ℝ E = Module.finrank ℝ G + Module.finrank ℝ F)
  (hf : ContDiff ℝ 1 f)
  (hreg : Function.Surjective (fderiv ℝ f x₀)) :
  ∃ e : E ≃L[ℝ] G × F, ∃ U : Set G, ∃ _ : U ∈ 𝓝 (e x₀).1,
    ∃ g : G → F, ContDiffOn ℝ 1 g U ∧ ∃ V ∈ 𝓝 x₀, V ∩ f ⁻¹' {f x₀} =
    V ∩ e ⁻¹' {p : G × F | p.1 ∈ U ∧ p.2 = g p.1} :=
  contDiff_exists_localGraph_of_surjective_fderiv_eq_aux hdim hf hreg


-- created on 2026-10-20
-- updated on 2026-12-17
