module
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.ProjectionTheory.code.OrthogonalityTubes.Part3
open OrthogonalityTubes MeasureTheory


/--
[l2Inner_eq_zero_of_pointwise_disjoint](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/OrthogonalityTubes.lean)
-/
@[path]
private lemma main
  {f g : EuclideanSpace ℝ (Fin 2) → ℂ}
-- given
  (h : ∀ ξ, f ξ = 0 ∨ g ξ = 0) :
-- imply
  l2Inner f g = 0 := by
-- proof
  unfold l2Inner
  have heq : (fun x => f x * starRingEnd ℂ (g x)) = 0 := by
    ext x
    exact Or.elim (h x)
      (fun hf => by simp [hf])
      (fun hg => by simp [hg])
  rw [heq]
  simp

/--
[Tube.carrier_nonempty](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/OrthogonalityTubes.lean)
-/
@[path]
private lemma carrier_nonempty
  {R : ℝ}
  {T : Tube R}
-- given
  (hR : R ≥ 1) :
-- imply
  (T.carrier : Set (EuclideanSpace ℝ (Fin 2))).Nonempty := by
-- proof
  refine ⟨T.center, ?_⟩
  simp only [Tube.carrier, rectangleCarrier, Set.mem_ofPred_eq, sub_self, inner_zero_left,
    abs_zero]
  exact ⟨by linarith [hR], by linarith [hR]⟩

/--
[disjoint_thickening_infDist](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/OrthogonalityTubes.lean)
-/
@[path]
private lemma disjoint_thickening_infDist
  {R r : ℝ}
  {T₁ T₂ : Tube R}
  {x : EuclideanSpace ℝ (Fin 2)}
-- given
  (hR : R ≥ 1)
  (hdisjoint : Disjoint (T₁.rNeighborhood r) (T₂.rNeighborhood r)) :
-- imply
  r ≤ Metric.infDist x T₁.carrier ∨ r ≤ Metric.infDist x T₂.carrier := by
-- proof
  by_contra hcon
  simp only [not_or, not_le] at hcon
  obtain ⟨h1, h2⟩ := hcon
  have hx1 : x ∈ T₁.rNeighborhood r := by
    simp only [Tube.rNeighborhood]
    rwa [Metric.mem_thickening_iff_infDist_lt (carrier_nonempty hR)]
  refine hdisjoint.ne_of_mem hx1 ?_ rfl
  ·
    simp only [Tube.rNeighborhood]
    rwa [Metric.mem_thickening_iff_infDist_lt (carrier_nonempty hR)]
-- Schwartz-type pointwise decay bound for the tube wave packet:
-- $|\phi_{T, r}(x)| \le r^{-1} (1 + d(x, T) / r)^{-N}$ for every $N > 0$.


-- created on 2026-10-23
-- updated on 2026-12-13
