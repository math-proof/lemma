module
public import Structure.Combinatorics.SimpleGraph.FleischnerStrong
@[expose] public section


namespace SimpleGraph.Walk

/-- Edge identities in the union of a cycle and one trail cover for every outside component. -/
abbrev TrailSystemEdge {V : Type u} {G : SimpleGraph V} {x : V} (c : G.Walk x x)
    (cover : (D : c.outsideGraph.ConnectedComponent) → c.ComponentTrailCover D) : Type u :=
  ULift.{u} (Fin c.length) ⊕ Σ D, (cover D).Edge

end SimpleGraph.Walk
