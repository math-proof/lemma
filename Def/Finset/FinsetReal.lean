module
public import Mathlib.Topology.MetricSpace.Defs
@[expose] public section


/-- The set of distances determined by a finite set of points in a metric space. -/
noncomputable def Finset.distanceSet {X : Type*} [MetricSpace X] (points : Finset X) : Finset ℝ :=
  points.offDiag.image fun (pair : X × X) => dist pair.1 pair.2
