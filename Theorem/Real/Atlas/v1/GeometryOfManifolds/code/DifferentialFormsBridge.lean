module
public import Def.v1.Atlas.GeometryOfManifolds.code.DifferentialFormsBridge.Part2
public section
open scoped Manifold


namespace MfdDiffForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {k : ℕ}

/--
[ext](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/DifferentialFormsBridge.lean)
-/
theorem ext
  {ω η : MfdDiffForm k I M}
-- given
  (h : ∀ x, ω x = η x) :
-- imply
  ω = η :=
-- proof
  funext h

/--
[pullbackForm_id](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/DifferentialFormsBridge.lean)
-/
theorem pullbackForm_id
  [IsManifold I ⊤ M]
  {ω : MfdDiffForm k I M} :
-- imply
  pullbackForm (I := I) (J := I) id ω = ω := by
-- proof
  funext x
  simp only [pullbackForm, id, mfderiv_id]
  exact AlternatingMap.compLinearMap_id (ω x)

end MfdDiffForm
