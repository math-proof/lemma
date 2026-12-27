module
public import Def.FC.OeisA108081_count_words_in_x_is_a_shifted.Part8
@[expose] public section


namespace OeisA108081

open Nat in
public inductive CoordPath : List EdgeCoord → Prop
  | nil : CoordPath []
  | singleton (q : EdgeCoord) : CoordPath [q]
  | cons {q r : EdgeCoord} {s : List EdgeCoord} (hqr : CoordAdjacent q r) (hrs : CoordPath (r :: s)) : CoordPath (q :: r :: s)

end OeisA108081
