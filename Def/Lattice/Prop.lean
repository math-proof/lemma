module
public import Def.StatisticalMechanics.Code.Lattice.WhitneyCorrect.Part3
@[expose] public section


def StatMech.Lattice.whc_WhitneyColoringResidue : Prop :=
  ∀ (H : SimpleGraph (Site 2)) (p q f0 g0 : Site 2),
    (hypercubicLattice 2).Adj p q → s(p, q) ∉ H.edgeSet →
    (hypercubicLattice 2).Adj f0 g0 → sharedPrimalEdge f0 g0 = s(p, q) →
    ∃ φ : Site 2 → Prop, whc_CutColoring H f0 g0 φ ∧
      (H.Reachable p q ↔ ¬ (φ f0 ↔ φ g0)) ∧
      ((φ f0 ↔ φ g0) → ((whb_faceRegion H).deleteEdges {s(f0, g0)}).Reachable f0 g0)
