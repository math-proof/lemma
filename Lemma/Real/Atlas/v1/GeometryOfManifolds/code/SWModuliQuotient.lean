module
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.GeometryOfManifolds.code.SWModuliQuotient


/--
[SWModuliQuotient.mk_surjective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/SWModuliQuotient.lean)
-/
@[path]
private lemma main
  [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [AddCommGroup Ω1]
  [Module ℝ Ω1]
  [AddCommGroup Ω2]
  [Module ℝ Ω2]
  {s : SpinCStructure M Ω1 Ω2}
  {g : GaugeActionData s} :
-- imply
  Function.Surjective (SWModuliQuotient.mk g) := by
-- proof
  intro q
  induction q using Quotient.ind with
  | _ x => exact ⟨x, rfl⟩

/--
[SWModuliQuotient.supNormSq_nonneg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/SWModuliQuotient.lean)
-/
@[path]
private lemma supNormSq_nonneg
  [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [AddCommGroup Ω1]
  [Module ℝ Ω1]
  [AddCommGroup Ω2]
  [Module ℝ Ω2]
  {s : SpinCStructure M Ω1 Ω2}
  {g : GaugeActionData s}
  {q : SWModuliQuotient g} :
-- imply
  0 ≤ SWModuliQuotient.supNormSq (gd := g) (q := q) := by
-- proof
  induction q using Quotient.ind with
  | _ x => exact x.supNormSq_nonneg

/--
[SWModuliQuotient.no_reducibles_generic](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/SWModuliQuotient.lean)
-/
@[path]
private lemma no_reducibles_generic
  [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 4))) ⊤ M]
  [CompactSpace M]
  [AddCommGroup Ω1]
  [Module ℝ Ω1]
  [AddCommGroup Ω2]
  [Module ℝ Ω2]
  [htop : Has4ManifoldTopology M]
  {s : SpinCStructure M Ω1 Ω2} [IsGenericPair s]
  {g : GaugeActionData s}
  {x : SWSolution s}
-- given
  (hb₂_pos : htop.Q.b₂_plus ≥ 1) :
-- imply
  ¬(SWModuliQuotient.IsReducible g (SWModuliQuotient.mk g x)) := by
-- proof
  intro hred
  exact IsGenericPair.no_reducible_solutions hb₂_pos x
    ((x.isReducible_iff_supNormSq_zero).mpr hred)
-- Dimension formula for the SW moduli space:
-- $4d = c_1(L)^2 - (2\chi(M) + 3\sigma(M))$ for some integer $d \in \mathbb{Z}$.


-- created on 2026-10-23
-- updated on 2026-12-13
