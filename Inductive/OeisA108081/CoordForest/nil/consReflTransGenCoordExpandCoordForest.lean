module
public import Mathlib
@[expose] public section


namespace OeisA108081

open Nat in
public inductive CoordForest (root : EdgeCoord) : List EdgeCoord → Prop
  | nil : CoordForest root []
  | cons {u v : List EdgeCoord} : Relation.ReflTransGen CoordExpand [root] u → CoordForest root v → CoordForest root (u ++ v)

end OeisA108081
