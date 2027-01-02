module
public import Structure.v1.Atlas.ProjectionTheory.code.LMWY
@[expose] public section
open Matrix


/-- The unipotent orbit closure of x stays at distance at least η from every proper
homogeneous subspace; the diophantine condition under which LMWY proves polynomial
density of the orbit. -/
def HomogeneousDynamics.IsOrbitFarFromProperHomogeneous
    [PseudoMetricSpace (SpecialLinearGroup (Fin 3) ℝ ⧸ SL3Z)]
    (x : SpecialLinearGroup (Fin 3) ℝ ⧸ SL3Z) (η : ℝ) : Prop :=
  ∀ Y : ProperHomogeneousSubspace,
    ∀ y ∈ closure (Set.range (fun t : ℝ => unipotentElem t • x)),
      Metric.infDist y Y.carrier ≥ η
