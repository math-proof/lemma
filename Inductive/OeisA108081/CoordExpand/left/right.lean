module
public import Def.FC.OeisA108081_count_words_in_x_is_a_shifted.Part6
@[expose] public section


namespace OeisA108081

open Nat in
public inductive CoordExpand : List EdgeCoord → List EdgeCoord → Prop
  | left (p s : List EdgeCoord) (q : EdgeCoord) : CoordExpand (p ++ q :: s) (p ++ coordLeft q :: q :: s)
  | right (p s : List EdgeCoord) (q : EdgeCoord) : CoordExpand (p ++ q :: s) (p ++ q :: coordRight q :: s)

end OeisA108081
