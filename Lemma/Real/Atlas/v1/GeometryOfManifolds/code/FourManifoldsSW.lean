module
public import Initialize.Tactic.Attr.Basic
public import Theorem.v1.Atlas.GeometryOfManifolds.code.FourManifoldsSW.Part2
open Manifold
attribute [local instance] SpinCStructure.instACGPlus SpinCStructure.instModPlus SpinCStructure.instACGMinus SpinCStructure.instModMinus


/--
[posdef_signature_eq_b₂](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/FourManifoldsSW.lean)
-/
public abbrev posdef_signature_eq_b₂
-- given
  (Q : IntersectionForm)
  (h : Q.IsPositiveDefinite) :
-- imply
  Q.signature = (Q.b₂ : ℤ) := by
-- proof
  rw [Q.signature_eq, Q.rank_decomp]
  unfold IntersectionForm.IsPositiveDefinite at h
  simp [h]

/--
[negdef_signature_eq_neg_b₂](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/FourManifoldsSW.lean)
-/
public abbrev negdef_signature_eq_neg_b₂
-- given
  (Q : IntersectionForm)
  (h : Q.IsNegativeDefinite) :
-- imply
  Q.signature = -(Q.b₂ : ℤ) := by
-- proof
  rw [Q.signature_eq, Q.rank_decomp]
  unfold IntersectionForm.IsNegativeDefinite at h
  simp [h]

/--
[SWSolution.weitzenbock_decomp](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/FourManifoldsSW.lean)
-/
public abbrev SWSolution.weitzenbock_decomp
  [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [AddCommGroup Ω1]
  [Module ℝ Ω1]
  [AddCommGroup Ω2]
  [Module ℝ Ω2]
  {s : SpinCStructure M Ω1 Ω2}
  {x : SWSolution s} :
-- imply
  x.diracSqInnerProd = x.connLapInnerProd + x.scalarCurvatureVal / 4 * x.supNormSq + 1 / 2 * x.cliffordInnerProd := by
-- proof
  have h_split := x.diracSq_split
  have h_diag := x.diagonal_eq
  have h_offdiag := x.offdiagonal_eq
  linarith

/--
[SWSolution.weitzenbock_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/FourManifoldsSW.lean)
-/
public abbrev SWSolution.weitzenbock_eq
  [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [AddCommGroup Ω1]
  [Module ℝ Ω1]
  [AddCommGroup Ω2]
  [Module ℝ Ω2]
  {s : SpinCStructure M Ω1 Ω2}
  {x : SWSolution s} :
-- imply
  x.connLapInnerProd + x.scalarCurvatureVal / 4 * x.supNormSq + 1 / 2 * x.cliffordInnerProd = 0 := by
-- proof
  have h1 := x.weitzenbock_decomp
  have h2 := x.dirac_kernel
  linarith

/--
[SWSolution.bochner_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/FourManifoldsSW.lean)
-/
public abbrev SWSolution.bochner_eq
  [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [AddCommGroup Ω1]
  [Module ℝ Ω1]
  [AddCommGroup Ω2]
  [Module ℝ Ω2]
  {s : SpinCStructure M Ω1 Ω2}
  {x : SWSolution s} :
-- imply
  x.laplacianTerm + x.covDerivNormSq + x.scalarCurvatureVal / 4 * x.supNormSq + 1/4 * x.supNormSq ^ (2 : ℕ) = 0 := by
-- proof
  have hW := x.weitzenbock_eq
  have hIBP := x.integration_by_parts_eq
  have hCurv := x.clifford_quadratic_eq
  linarith

/--
[clifford_quadratic_from_curvature](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/FourManifoldsSW.lean)
-/
public abbrev clifford_quadratic_from_curvature
  [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [AddCommGroup Ω1]
  [Module ℝ Ω1]
  [AddCommGroup Ω2]
  [Module ℝ Ω2]
  {s : SpinCStructure M Ω1 Ω2}
  {x : SWSolution s} :
-- imply
  s.hermitianInnerPlus (s.γ_on_2forms x.F_A_plus x.ψ) x.ψ = 1 / 2 * x.supNormSq ^ (2 : ℕ) := by
-- proof
  rw [x.curvature_eq_applied]
  unfold SpinCStructure.tracelessQuadratic
  have h_norm := s.hermitian_norm_compat x.ψ
  rw [h_norm, x.supNormSq_eq]
  have h_sub : s.normSqPlus x.ψ • x.ψ - (1 / 2 * s.normSqPlus x.ψ) • x.ψ =
    (1 / 2 * s.normSqPlus x.ψ) • x.ψ := by
    rw [← sub_smul]; congr 1; ring
  rw [h_sub]
  rw [s.hermitian_smul_left]
  rw [s.hermitian_norm_compat]
  ring

/--
[SWSolution.clifford_quadratic_derived](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/FourManifoldsSW.lean)
-/
public abbrev SWSolution.clifford_quadratic_derived
  [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [AddCommGroup Ω1]
  [Module ℝ Ω1]
  [AddCommGroup Ω2]
  [Module ℝ Ω2]
  {s : SpinCStructure M Ω1 Ω2}
  {x : SWSolution s} :
-- imply
  x.cliffordInnerProd = 1 / 2 * x.supNormSq ^ (2 : ℕ) := by
-- proof
  rw [x.clifford_inner_from_gamma]
  exact clifford_quadratic_from_curvature (s := s) (x := x)

/--
[SWSolution.isReducible_iff_supNormSq_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/FourManifoldsSW.lean)
-/
public abbrev SWSolution.isReducible_iff_supNormSq_zero
  [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [AddCommGroup Ω1]
  [Module ℝ Ω1]
  [AddCommGroup Ω2]
  [Module ℝ Ω2]
  {s : SpinCStructure M Ω1 Ω2}
  {x : SWSolution s} :
-- imply
  x.isReducible ↔ x.supNormSq = 0 := by
-- proof
  unfold SWSolution.isReducible
  rw [x.supNormSq_eq]
  exact (s.normSq_zero_iff x.ψ).symm

/--
[IsSWSolution.toPerturbed](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/FourManifoldsSW.lean)
-/
public abbrev IsSWSolution.toPerturbed
  [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [AddCommGroup Ω1]
  [Module ℝ Ω1]
  [AddCommGroup Ω2]
  [Module ℝ Ω2]
  {s : SpinCStructure M Ω1 Ω2}
  {x : SWSolution s}
-- given
  (h : IsSWSolution x)
  (h_γ_zero : ∀ φ : s.SectionsPlus, s.γ_on_2forms (0 : Ω2) φ = 0) :
-- imply
  IsSWSolutionWith x (0 : Ω2) :=
-- proof
  { dirac_eq := h.dirac_eq
    curvature_eq := fun φ => by
      simp only [h_γ_zero φ, add_zero]
      exact h.curvature_eq φ }

/--
[IsSWSolution.ofPerturbed](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/FourManifoldsSW.lean)
-/
public abbrev IsSWSolution.ofPerturbed
  [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [AddCommGroup Ω1]
  [Module ℝ Ω1]
  [AddCommGroup Ω2]
  [Module ℝ Ω2]
  {s : SpinCStructure M Ω1 Ω2}
  {x : SWSolution s}
-- given
  (h : IsSWSolutionWith x (0 : Ω2))
  (h_γ_zero : ∀ φ : s.SectionsPlus, s.γ_on_2forms (0 : Ω2) φ = 0) :
-- imply
  IsSWSolution x :=
-- proof
  { dirac_eq := h.dirac_eq
    curvature_eq := fun φ => by
      have := h.curvature_eq φ
      simp only [h_γ_zero φ, add_zero] at this
      exact this }

/--
[IsSWSolutionWith.dirac_vanishes](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/FourManifoldsSW.lean)
-/
public abbrev IsSWSolutionWith.dirac_vanishes
  [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [AddCommGroup Ω1]
  [Module ℝ Ω1]
  [AddCommGroup Ω2]
  [Module ℝ Ω2]
  {s : SpinCStructure M Ω1 Ω2}
  {x : SWSolution s}
  {μ : Ω2}
-- given
  (h : IsSWSolutionWith x μ) :
-- imply
  x.dirac.D_plus x.ψ = 0 :=
-- proof
  h.dirac_eq

/--
[IsSWSolutionWith.ofIsSWSolution](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/FourManifoldsSW.lean)
-/
public abbrev IsSWSolutionWith.ofIsSWSolution
  [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [AddCommGroup Ω1]
  [Module ℝ Ω1]
  [AddCommGroup Ω2]
  [Module ℝ Ω2]
  {s : SpinCStructure M Ω1 Ω2}
  {x : SWSolution s}
  {μ : Ω2}
-- given
  (h_dirac : x.dirac.D_plus x.ψ = 0)
  (h_curv : ∀ φ : s.SectionsPlus, s.γ_on_2forms x.F_A_plus φ = s.tracelessQuadratic x.ψ φ + s.γ_on_2forms μ φ) :
-- imply
  IsSWSolutionWith x μ :=
-- proof
  { dirac_eq := h_dirac
    curvature_eq := h_curv }

/--
[GaugeActionData.free_iff_irreducible](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/FourManifoldsSW.lean)
-/
public abbrev GaugeActionData.free_iff_irreducible
  [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [AddCommGroup Ω1]
  [Module ℝ Ω1]
  [AddCommGroup Ω2]
  [Module ℝ Ω2]
  {s : SpinCStructure M Ω1 Ω2}
  {g : GaugeActionData s}
  {x : SWSolution s}
  {f : g.GaugeGroup}
-- given
  (h_irr : ¬x.isReducible)
  (h_fix : g.gauge_action f x = x) :
-- imply
  f = 1 :=
-- proof
  g.gauge_free_on_irreducible x h_irr f h_fix

/--
[SmoothGaugeGroup.ext](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/FourManifoldsSW.lean)
-/
public abbrev SmoothGaugeGroup.ext
  [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  {f g : SmoothGaugeGroup M}
-- given
  (h : f.1 = g.1) :
-- imply
  f = g :=
-- proof
  Subtype.ext h

/--
[SWModuliQuotient.eq_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/FourManifoldsSW.lean)
-/
public abbrev SWModuliQuotient.eq_iff
  [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [AddCommGroup Ω1]
  [Module ℝ Ω1]
  [AddCommGroup Ω2]
  [Module ℝ Ω2]
  {s : SpinCStructure M Ω1 Ω2}
  {g : GaugeActionData s}
  {x y : SWSolution s} :
-- imply
  SWModuliQuotient.mk g x = SWModuliQuotient.mk g y ↔ ∃ h : g.GaugeGroup, g.gauge_action h x = y :=
-- proof
  Quotient.eq (r := g.gaugeEquivSetoid)

/--
[GaugeActionData.gaugeEquivSetoid_iff_orbitRel](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/FourManifoldsSW.lean)
-/
public abbrev GaugeActionData.gaugeEquivSetoid_iff_orbitRel
  [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [AddCommGroup Ω1]
  [Module ℝ Ω1]
  [AddCommGroup Ω2]
  [Module ℝ Ω2]
  {s : SpinCStructure M Ω1 Ω2}
  {g : GaugeActionData s}
  {x y : SWSolution s} :
-- imply
  g.gaugeEquivSetoid.r x y ↔ (∃ h : g.GaugeGroup, g.gauge_action h x = y) :=
-- proof
  Iff.rfl

/--
[weitzenboeck_maximum_principle](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/FourManifoldsSW.lean)
-/
public abbrev weitzenboeck_maximum_principle
  [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [hsc : HasScalarCurvature M]
  [AddCommGroup Ω1]
  [Module ℝ Ω1]
  [AddCommGroup Ω2]
  [Module ℝ Ω2]
  {s : SpinCStructure M Ω1 Ω2}
  {x : SWSolution s}
-- given
  (h_sc : x.scalarCurvatureVal = hsc.scalarCurvature) :
-- imply
  hsc.scalarCurvature * x.supNormSq + x.supNormSq ^ (2 : ℕ) ≤ 0 := by
-- proof
  have h1 := x.laplacianTerm_nonneg
  have h2 := x.covDerivNormSq_nonneg
  have h3 := x.bochner_eq
  rw [h_sc] at h3
  nlinarith [sq_nonneg x.supNormSq]

/--
[sw_apriori_bound](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/FourManifoldsSW.lean)
-/
public abbrev sw_apriori_bound
  [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [hsc : HasScalarCurvature M]
  [AddCommGroup Ω1]
  [Module ℝ Ω1]
  [AddCommGroup Ω2]
  [Module ℝ Ω2]
  {s : SpinCStructure M Ω1 Ω2}
  {x : SWSolution s}
-- given
  (h_sc : x.scalarCurvatureVal = hsc.scalarCurvature) :
-- imply
  x.supNormSq ≤ max (-hsc.scalarCurvature) 0 := by
-- proof
  have hineq := weitzenboeck_maximum_principle (x := x) h_sc
  have ht := x.supNormSq_nonneg
  if ht0 : x.supNormSq = 0 then
    rw [ht0]
    exact le_max_right _ _
  else
    have ht_pos : 0 < x.supNormSq := lt_of_le_of_ne ht (Ne.symm ht0)
    have h2 : hsc.scalarCurvature + x.supNormSq ≤ 0 := by
      nlinarith [sq_nonneg x.supNormSq]
    exact le_max_of_le_left (by linarith)

/--
[posdef_signature_eq_b](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/FourManifoldsSW.lean)
-/
public abbrev posdef_signature_eq_b_eq
-- given
  (Q : IntersectionForm)
  (h : Q.IsPositiveDefinite) :
-- imply
  Q.signature = (Q.b₂ : ℤ) := by
-- proof
  exact posdef_signature_eq_b₂ Q h

/--
[negdef_signature_eq_neg_b](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/FourManifoldsSW.lean)
-/
public abbrev negdef_signature_eq_neg_b_eq
-- given
  (Q : IntersectionForm)
  (h : Q.IsNegativeDefinite) :
-- imply
  Q.signature = -(Q.b₂ : ℤ) := by
-- proof
  exact negdef_signature_eq_neg_b₂ Q h

/--
[GaugeEquiv.refl](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/FourManifoldsSW.lean)
-/
public abbrev refl_eq
  [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [AddCommGroup Ω1]
  [Module ℝ Ω1]
  [AddCommGroup Ω2]
  [Module ℝ Ω2]
  {s : SpinCStructure M Ω1 Ω2}
  {g : GaugeActionData s}
  {x : SWSolution s} :
-- imply
  GaugeEquiv g x x := by
-- proof
  exact GaugeEquiv.refl g x

/--
[negOneCircle_sq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/FourManifoldsSW.lean)
-/
public abbrev negOneCircle_sq_eq :
-- imply
  (negOneCircle : Circle) ^ (2 : ℕ) = 1 := by
-- proof
  exact negOneCircle_sq

/--
[posdef_signature_eq_b₂](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/FourManifoldsSW.lean)
-/
@[path]
private lemma main
  {Q : IntersectionForm}
-- given
  (h : Q.IsPositiveDefinite) :
-- imply
  Q.signature = (Q.b₂ : ℤ) :=
-- proof
  posdef_signature_eq_b₂ Q h

/--
[negdef_signature_eq_neg_b₂](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/FourManifoldsSW.lean)
-/
@[path]
private lemma negdef_signature_eq_neg_b₂_path
  {Q : IntersectionForm}
-- given
  (h : Q.IsNegativeDefinite) :
-- imply
  Q.signature = -(Q.b₂ : ℤ) :=
-- proof
  negdef_signature_eq_neg_b₂ Q h

/--
[SWSolution.weitzenbock_decomp](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/FourManifoldsSW.lean)
-/
@[path]
private lemma weitzenbock_decomp_path
  [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [AddCommGroup Ω1]
  [Module ℝ Ω1]
  [AddCommGroup Ω2]
  [Module ℝ Ω2]
  {s : SpinCStructure M Ω1 Ω2}
  {x : SWSolution s} :
-- imply
  x.diracSqInnerProd = x.connLapInnerProd + x.scalarCurvatureVal / 4 * x.supNormSq + 1 / 2 * x.cliffordInnerProd :=
-- proof
  SWSolution.weitzenbock_decomp (s := s) (x := x)

/--
[SWSolution.weitzenbock_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/FourManifoldsSW.lean)
-/
@[path]
private lemma weitzenbock_eq_path
  [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [AddCommGroup Ω1]
  [Module ℝ Ω1]
  [AddCommGroup Ω2]
  [Module ℝ Ω2]
  {s : SpinCStructure M Ω1 Ω2}
  {x : SWSolution s} :
-- imply
  x.connLapInnerProd + x.scalarCurvatureVal / 4 * x.supNormSq + 1 / 2 * x.cliffordInnerProd = 0 :=
-- proof
  SWSolution.weitzenbock_eq (s := s) (x := x)

/--
[SWSolution.bochner_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/FourManifoldsSW.lean)
-/
@[path]
private lemma bochner_eq_path
  [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [AddCommGroup Ω1]
  [Module ℝ Ω1]
  [AddCommGroup Ω2]
  [Module ℝ Ω2]
  {s : SpinCStructure M Ω1 Ω2}
  {x : SWSolution s} :
-- imply
  x.laplacianTerm + x.covDerivNormSq + x.scalarCurvatureVal / 4 * x.supNormSq + 1/4 * x.supNormSq ^ (2 : ℕ) = 0 :=
-- proof
  SWSolution.bochner_eq (s := s) (x := x)

/--
[clifford_quadratic_from_curvature](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/FourManifoldsSW.lean)
-/
@[path]
private lemma clifford_quadratic_from_curvature_path
  [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [AddCommGroup Ω1]
  [Module ℝ Ω1]
  [AddCommGroup Ω2]
  [Module ℝ Ω2]
  {s : SpinCStructure M Ω1 Ω2}
  {x : SWSolution s} :
-- imply
  s.hermitianInnerPlus (s.γ_on_2forms x.F_A_plus x.ψ) x.ψ = 1 / 2 * x.supNormSq ^ (2 : ℕ) :=
-- proof
  clifford_quadratic_from_curvature (s := s) (x := x)

/--
[SWSolution.clifford_quadratic_derived](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/FourManifoldsSW.lean)
-/
@[path]
private lemma clifford_quadratic_derived_path
  [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [AddCommGroup Ω1]
  [Module ℝ Ω1]
  [AddCommGroup Ω2]
  [Module ℝ Ω2]
  {s : SpinCStructure M Ω1 Ω2}
  {x : SWSolution s} :
-- imply
  x.cliffordInnerProd = 1 / 2 * x.supNormSq ^ (2 : ℕ) :=
-- proof
  SWSolution.clifford_quadratic_derived (s := s) (x := x)

/--
[SWSolution.isReducible_iff_supNormSq_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/FourManifoldsSW.lean)
-/
@[path]
private lemma isReducible_iff_supNormSq_zero_path
  [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [AddCommGroup Ω1]
  [Module ℝ Ω1]
  [AddCommGroup Ω2]
  [Module ℝ Ω2]
  {s : SpinCStructure M Ω1 Ω2}
  {x : SWSolution s} :
-- imply
  x.isReducible ↔ x.supNormSq = 0 :=
-- proof
  SWSolution.isReducible_iff_supNormSq_zero (s := s) (x := x)

/--
[IsSWSolution.toPerturbed](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/FourManifoldsSW.lean)
-/
@[path]
private lemma toPerturbed_path
  [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [AddCommGroup Ω1]
  [Module ℝ Ω1]
  [AddCommGroup Ω2]
  [Module ℝ Ω2]
  {s : SpinCStructure M Ω1 Ω2}
  {x : SWSolution s}
-- given
  (h : IsSWSolution x)
  (h_γ_zero : ∀ φ : s.SectionsPlus, s.γ_on_2forms (0 : Ω2) φ = 0) :
-- imply
  IsSWSolutionWith x (0 : Ω2) :=
-- proof
  IsSWSolution.toPerturbed (s := s) (x := x) h h_γ_zero

/--
[IsSWSolution.ofPerturbed](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/FourManifoldsSW.lean)
-/
@[path]
private lemma ofPerturbed_path
  [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [AddCommGroup Ω1]
  [Module ℝ Ω1]
  [AddCommGroup Ω2]
  [Module ℝ Ω2]
  {s : SpinCStructure M Ω1 Ω2}
  {x : SWSolution s}
-- given
  (h : IsSWSolutionWith x (0 : Ω2))
  (h_γ_zero : ∀ φ : s.SectionsPlus, s.γ_on_2forms (0 : Ω2) φ = 0) :
-- imply
  IsSWSolution x :=
-- proof
  IsSWSolution.ofPerturbed (s := s) (x := x) h h_γ_zero

/--
[IsSWSolutionWith.dirac_vanishes](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/FourManifoldsSW.lean)
-/
@[path]
private lemma dirac_vanishes_path
  [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [AddCommGroup Ω1]
  [Module ℝ Ω1]
  [AddCommGroup Ω2]
  [Module ℝ Ω2]
  {s : SpinCStructure M Ω1 Ω2}
  {x : SWSolution s}
  {μ : Ω2}
-- given
  (h : IsSWSolutionWith x μ) :
-- imply
  x.dirac.D_plus x.ψ = 0 :=
-- proof
  IsSWSolutionWith.dirac_vanishes (s := s) (x := x) (μ := μ) h

/--
[IsSWSolutionWith.ofIsSWSolution](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/FourManifoldsSW.lean)
-/
@[path]
private lemma ofIsSWSolution_path
  [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [AddCommGroup Ω1]
  [Module ℝ Ω1]
  [AddCommGroup Ω2]
  [Module ℝ Ω2]
  {s : SpinCStructure M Ω1 Ω2}
  {x : SWSolution s}
  {μ : Ω2}
-- given
  (h_dirac : x.dirac.D_plus x.ψ = 0)
  (h_curv : ∀ φ : s.SectionsPlus, s.γ_on_2forms x.F_A_plus φ = s.tracelessQuadratic x.ψ φ + s.γ_on_2forms μ φ) :
-- imply
  IsSWSolutionWith x μ :=
-- proof
  IsSWSolutionWith.ofIsSWSolution (s := s) (x := x) (μ := μ) h_dirac h_curv

/--
[GaugeActionData.free_iff_irreducible](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/FourManifoldsSW.lean)
-/
@[path]
private lemma free_iff_irreducible_path
  [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [AddCommGroup Ω1]
  [Module ℝ Ω1]
  [AddCommGroup Ω2]
  [Module ℝ Ω2]
  {s : SpinCStructure M Ω1 Ω2}
  {g : GaugeActionData s}
  {x : SWSolution s}
  {f : g.GaugeGroup}
-- given
  (h_irr : ¬x.isReducible)
  (h_fix : g.gauge_action f x = x) :
-- imply
  f = 1 :=
-- proof
  GaugeActionData.free_iff_irreducible (s := s) (g := g) (x := x) (f := f) h_irr h_fix

/--
[SmoothGaugeGroup.ext](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/FourManifoldsSW.lean)
-/
@[path]
private lemma ext_path
  [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  {f g : SmoothGaugeGroup M}
-- given
  (h : f.1 = g.1) :
-- imply
  f = g :=
-- proof
  SmoothGaugeGroup.ext (f := f) (g := g) h

/--
[SWModuliQuotient.eq_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/FourManifoldsSW.lean)
-/
@[path]
private lemma eq_iff_path
  [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [AddCommGroup Ω1]
  [Module ℝ Ω1]
  [AddCommGroup Ω2]
  [Module ℝ Ω2]
  {s : SpinCStructure M Ω1 Ω2}
  {g : GaugeActionData s}
  {x y : SWSolution s} :
-- imply
  SWModuliQuotient.mk g x = SWModuliQuotient.mk g y ↔ ∃ h : g.GaugeGroup, g.gauge_action h x = y :=
-- proof
  SWModuliQuotient.eq_iff (s := s) (g := g) (x := x) (y := y)

/--
[GaugeActionData.gaugeEquivSetoid_iff_orbitRel](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/FourManifoldsSW.lean)
-/
@[path]
private lemma gaugeEquivSetoid_iff_orbitRel_path
  [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [AddCommGroup Ω1]
  [Module ℝ Ω1]
  [AddCommGroup Ω2]
  [Module ℝ Ω2]
  {s : SpinCStructure M Ω1 Ω2}
  {g : GaugeActionData s}
  {x y : SWSolution s} :
-- imply
  g.gaugeEquivSetoid.r x y ↔ (∃ h : g.GaugeGroup, g.gauge_action h x = y) :=
-- proof
  GaugeActionData.gaugeEquivSetoid_iff_orbitRel (s := s) (g := g) (x := x) (y := y)

/--
[weitzenboeck_maximum_principle](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/FourManifoldsSW.lean)
-/
@[path]
private lemma weitzenboeck_maximum_principle_path
  [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [hsc : HasScalarCurvature M]
  [AddCommGroup Ω1]
  [Module ℝ Ω1]
  [AddCommGroup Ω2]
  [Module ℝ Ω2]
  {s : SpinCStructure M Ω1 Ω2}
  {x : SWSolution s}
-- given
  (h_sc : x.scalarCurvatureVal = hsc.scalarCurvature) :
-- imply
  hsc.scalarCurvature * x.supNormSq + x.supNormSq ^ (2 : ℕ) ≤ 0 :=
-- proof
  weitzenboeck_maximum_principle (s := s) (x := x) h_sc

/--
[sw_apriori_bound](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/FourManifoldsSW.lean)
-/
@[path]
private lemma sw_apriori_bound_path
  [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [hsc : HasScalarCurvature M]
  [AddCommGroup Ω1]
  [Module ℝ Ω1]
  [AddCommGroup Ω2]
  [Module ℝ Ω2]
  {s : SpinCStructure M Ω1 Ω2}
  {x : SWSolution s}
-- given
  (h_sc : x.scalarCurvatureVal = hsc.scalarCurvature) :
-- imply
  x.supNormSq ≤ max (-hsc.scalarCurvature) 0 :=
-- proof
  sw_apriori_bound (s := s) (x := x) h_sc

/--
[posdef_signature_eq_b](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/FourManifoldsSW.lean)
-/
@[path]
private lemma posdef_signature_eq_b_eq_path
  {Q : IntersectionForm}
-- given
  (h : Q.IsPositiveDefinite) :
-- imply
  Q.signature = (Q.b₂ : ℤ) :=
-- proof
  posdef_signature_eq_b_eq Q h

/--
[negdef_signature_eq_neg_b](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/FourManifoldsSW.lean)
-/
@[path]
private lemma negdef_signature_eq_neg_b_eq_path
  {Q : IntersectionForm}
-- given
  (h : Q.IsNegativeDefinite) :
-- imply
  Q.signature = -(Q.b₂ : ℤ) :=
-- proof
  negdef_signature_eq_neg_b_eq Q h

/--
[GaugeEquiv.refl](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/FourManifoldsSW.lean)
-/
@[path]
private lemma refl_eq_path
  [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [AddCommGroup Ω1]
  [Module ℝ Ω1]
  [AddCommGroup Ω2]
  [Module ℝ Ω2]
  {s : SpinCStructure M Ω1 Ω2}
  {g : GaugeActionData s}
  {x : SWSolution s} :
-- imply
  GaugeEquiv g x x :=
-- proof
  refl_eq (s := s) (g := g) (x := x)

/--
[negOneCircle_sq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/FourManifoldsSW.lean)
-/
@[path]
private lemma negOneCircle_sq_eq_path :
-- imply
  (negOneCircle : Circle) ^ (2 : ℕ) = 1 :=
-- proof
  negOneCircle_sq_eq


-- created on 2026-10-23
-- updated on 2026-12-19
