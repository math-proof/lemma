module
public import Def.v1.Atlas.GeometryOfManifolds.code.KahlerManifolds.Part2
public import Structure.v1.Atlas.GeometryOfManifolds.code.ConnectionsCurvature.Part7
public import Structure.v1.Atlas.GeometryOfManifolds.code.AdvancedKahler.Part2
@[expose] public section
open DifferentialFormSpace


/-- A distance function on the manifold (representing the Riemannian/Kähler
metric distance), satisfying the standard axioms of a pseudo-metric:
nonnegativity, symmetry, $d(p,p) = 0$, and the triangle inequality. -/
class ManifoldDist
    (VF : Type*) where
  mdist : VF → VF → ℝ
  mdist_nonneg : ∀ (p q : VF), 0 ≤ mdist p q
  mdist_symm : ∀ (p q : VF), mdist p q = mdist q p
  mdist_self : ∀ (p : VF), mdist p p = 0
  mdist_triangle : ∀ (p q r : VF), mdist p r ≤ mdist p q + mdist q r
