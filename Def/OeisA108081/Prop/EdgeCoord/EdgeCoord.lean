module
public import Abbrev.OeisA108081.Type
@[expose] public section


namespace OeisA108081

def CoordLeftSide (root q : EdgeCoord) : Prop :=
  if root.2 then root.1 ≤ q.1 else q.1 ≤ root.1

def CoordRightSide (root q : EdgeCoord) : Prop :=
  if root.2 then q.1 < root.1 else root.1 < q.1

end OeisA108081
