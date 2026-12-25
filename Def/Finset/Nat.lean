module
public import Def.Finset.FinsetReal
@[expose] public section
open scoped Finset


/--
Given a finite set of points in a metric space, we define the number of distinct distances
between pairs of points.
-/
noncomputable def Finset.distinctDistances {X : Type*} [MetricSpace X] (points : Finset X) : ℕ :=
  #(points.distanceSet)
