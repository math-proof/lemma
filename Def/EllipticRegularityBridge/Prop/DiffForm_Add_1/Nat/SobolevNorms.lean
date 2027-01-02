module
public import Structure.v1.Atlas.GeometryOfManifolds.code.EllipticRegularityBridge
@[expose] public section


/-- $\xi$ has Sobolev regularity $H^s$ iff $\|\xi\|_{H^s} < \infty$. -/
def EllipticRegularityBridge.HasSobolevRegularity {n k : ℕ} (snorms : SobolevNorms n k) (s : ℕ)
    (ξ : DiffForm n (k + 1)) : Prop :=
  ∃ (C : ℝ), snorms.norm s ξ ≤ C
