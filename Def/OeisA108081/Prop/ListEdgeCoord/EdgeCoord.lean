module
public import Def.FC.OeisA108081_count_words_in_x_is_a_shifted.Part6
public import Inductive.OeisA108081.CoordForest.nil.consReflTransGenCoordExpandCoordForest
@[expose] public section


namespace OeisA108081

def CoordRootDecomp (root : EdgeCoord) (w : List EdgeCoord) : Prop :=
  ∃ L R, CoordForest (coordLeft root) L ∧ CoordForest (coordRight root) R ∧
    w = L ++ root :: R

end OeisA108081
