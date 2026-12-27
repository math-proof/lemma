module
public import Def.v1.Atlas.GeometryOfManifolds.code.KahlerManifolds.Part2
public import Structure.v1.Atlas.GeometryOfManifolds.code.ConnectionsCurvature.Part7
public import Structure.v1.Atlas.GeometryOfManifolds.code.AdvancedKahler.Part2
public import Class.ManifoldDist.Type
@[expose] public section
open DifferentialFormSpace


/-- An $L^2$-norm structure on differential forms: a seminorm
$\|\cdot\|_{L^2}$ on each $\Omega^p$ satisfying the triangle inequality and
the scaling law $\|r\cdot\alpha\|_{L^2} = |r|\cdot\|\alpha\|_{L^2}$. -/
class L2NormSpace
    (Ω : ℕ → Type*) {VF : Type*} [inst : DifferentialFormSpace Ω VF] where
  l2norm : ∀ {p : ℕ}, Ω p → ℝ
  l2norm_nonneg : ∀ {p : ℕ} (α : Ω p), 0 ≤ l2norm α
  l2norm_add : ∀ {p : ℕ} (α β : Ω p), l2norm (α + β) ≤ l2norm α + l2norm β
  l2norm_smul : ∀ {p : ℕ} (r : ℝ) (α : Ω p), l2norm (r • α) = |r| * l2norm α
