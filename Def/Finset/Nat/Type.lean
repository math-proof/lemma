module
public import Mathlib.Topology.MetricSpace.Defs
@[expose] public section
open scoped Finset
open Classical in


/-- Given a finite set of points in a metric space, we define the number of distinct distances
between a given point and all other points. -/
noncomputable def Finset.distinctDistancesFrom {X : Type*} [MetricSpace X]
    (points : Finset X) (pt : X) : ℕ :=
  #((points.erase pt).image fun x => dist x pt)
