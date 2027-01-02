module
public import Abbrev.StatisticalMechanics.Code.FrontierD.SixVertexHorizontalCompletionBigrade
@[expose] public section


namespace StatMech.FrontierD

abbrev SixVertexVerticalColumnCompletion
    (T : EvenTorus) (horizontal : SixVertexHorizontalField T)
    (i : Fin T.width) :=
  {column : Fin T.height -> Bool // forall j,
    (horizontal
          (SixVertexArrows.cyclicPred T.width_pos i, j)).toNat +
        (!horizontal (i, j)).toNat +
        (column (SixVertexArrows.cyclicPred T.height_pos j)).toNat +
        (!column j).toNat = 2}

end StatMech.FrontierD
