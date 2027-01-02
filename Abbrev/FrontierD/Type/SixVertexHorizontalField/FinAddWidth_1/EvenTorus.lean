module
public import Theorem.StatisticalMechanics.Code.FrontierD.SixVertexCheckerHorizontalBigrade
public import Theorem.StatisticalMechanics.Code.FrontierD.SixVertexConfigurationPairBigrade.Part2
public import Def.StatisticalMechanics.Code.FrontierD.SixVertexHorizontalCompletionBigrade.Part5
public import Abbrev.FrontierD.Type.Bool.FinWidth.SixVertexHorizontalField.EvenTorus
@[expose] public section


namespace StatMech.FrontierD

abbrev SixVertexHorizontalAdmissibleSeamRow
    (T : EvenTorus) (sector : Fin (T.width + 1))
    (horizontal : SixVertexHorizontalField T) :=
  {row : SixVertexSector T.width sector.val //
    Nonempty ((i : Fin T.width) ->
      SixVertexVerticalColumnCompletionAtSeam T horizontal i
        (sixVertexSectorRow row i))}

abbrev SixVertexColumnCompletionFamilyInSector
    (T : EvenTorus) (sector : Fin (T.width + 1))
    (horizontal : SixVertexHorizontalField T) :=
  {columns : (i : Fin T.width) ->
      SixVertexVerticalColumnCompletion T horizontal i //
    sixVertexUpCount
      (fun i => (columns i).1 (svFinLast T.height_pos)) = sector.val}

end StatMech.FrontierD
