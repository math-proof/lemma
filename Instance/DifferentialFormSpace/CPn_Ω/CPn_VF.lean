module
public import Abbrev.v1.Atlas.GeometryOfManifolds.code.ComplexProjectiveSpace
@[expose] public section
open scoped Manifold ContDiff


/-- The differential-form-space structure on $\mathbb{CP}^n$. -/
noncomputable instance instCPnDFS (n : ℕ) :
    DifferentialFormSpace (CPn_Ω n) (CPn_VF n) :=
  manifoldDFS (𝓡 (2 * n)) (ComplexProjectiveSpace n)
