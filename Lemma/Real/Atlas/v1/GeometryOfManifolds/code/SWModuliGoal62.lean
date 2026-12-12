module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Structure.v1.Atlas.GeometryOfManifolds.code.SWModuliGoal62


/--
[SWGaugeEquivalent.refl](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/SWModuliGoal62.lean)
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
  {g : GaugeActionData s}
  {x : SWSolution s} :
-- imply
  SWGaugeEquivalent g x x :=
-- proof
  ⟨1, g.gauge_action_one x⟩

/--
[sw_moduli_dimension_formula](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/SWModuliGoal62.lean)
-/
@[path]
private lemma sw_moduli_dimension_formula
  [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 4))) ⊤ M]
  [CompactSpace M]
  [AddCommGroup Ω1]
  [Module ℝ Ω1]
  [AddCommGroup Ω2]
  [Module ℝ Ω2]
  [htop : Has4ManifoldTopology M]
  {s : SpinCStructure M Ω1 Ω2} [hgeneric : IsGenericPair s]
  {m : SWModuliSmoothManifold s}
  {x : SWSolution s}
-- given
  (hdim_eq_index : ∀ sol : SWSolution s, (m.dimension : ℤ) = hgeneric.fredholmIndex sol) :
-- imply
  (m.dimension : ℤ) * 4 = s.c₁_L - (2 * htop.euler + 3 * htop.Q.signature) := by
-- proof
  have hdim : (m.dimension : ℤ) = hgeneric.fredholmIndex x := hdim_eq_index x
  have hindex : hgeneric.fredholmIndex x * 4 =
    s.c₁_L - (2 * htop.euler + 3 * htop.Q.signature) :=
    hgeneric.fredholmIndex_eq x
  linarith
/-- Theorem 1: for generic \(g, \mu\), the SW moduli space \(\mathcal{M}\) is a smooth, compact, orientable manifold of dimension \(d(S) = \tfrac{1}{4}(c_1(L)^2 \cdot [X] - (2\chi + 3\sigma))\). -/


-- created on 2026-10-23
-- updated on 2026-12-12
