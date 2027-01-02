module
public import Theorem.StatisticalMechanics.Code.FrontierD.SixVertexCheckerHorizontalBigrade
public import Theorem.StatisticalMechanics.Code.FrontierD.SixVertexConfigurationPairBigrade.Part2
public import Theorem.StatisticalMechanics.Code.FrontierD.SixVertexHorizontalCompletionBigrade.Part3
public import Abbrev.FrontierD.Type.FinWidth.SixVertexHorizontalField.EvenTorus
@[expose] public section


namespace StatMech.FrontierD

abbrev SixVertexVerticalColumnCompletionAtSeam
    (T : EvenTorus) (horizontal : SixVertexHorizontalField T)
    (i : Fin T.width) (seam : Bool) :=
  {column : SixVertexVerticalColumnCompletion T horizontal i //
    column.1 (svFinLast T.height_pos) = seam}

end StatMech.FrontierD
