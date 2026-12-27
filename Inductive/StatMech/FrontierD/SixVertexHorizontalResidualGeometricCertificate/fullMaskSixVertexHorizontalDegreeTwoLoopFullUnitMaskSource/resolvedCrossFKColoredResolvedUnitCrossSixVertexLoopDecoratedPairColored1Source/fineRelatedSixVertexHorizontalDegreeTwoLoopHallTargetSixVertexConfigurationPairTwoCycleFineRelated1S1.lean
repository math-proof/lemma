module
public import Theorem.StatisticalMechanics.Code.FrontierD.SixVertexPositiveUnitComponentOrbit.Part7
public import Theorem.StatisticalMechanics.Code.FrontierD.SixVertexDegreeTwoHighChargeSpliceHallRouting.Part12
public import Def.StatisticalMechanics.Code.FrontierD.SixVertexPositiveUnitComponentResidualRouting.Part7
@[expose] public section


namespace StatMech.FrontierD

public inductive SixVertexHorizontalResidualGeometricCertificate
    {T : EvenTorus} {middle : Fin (T.width + 1)}
    {hmiddle_pos : 0 < middle.val} {hmiddle_lt : middle.val < T.width}
    {grade : Nat × Nat}
    (source : SixVertexHorizontalDegreeTwoLoopHallSource T middle
      hmiddle_pos hmiddle_lt grade) : Type
  | fullMask
      (certificate : SixVertexHorizontalDegreeTwoLoopFullUnitMask source)
  | resolvedCross
      (cross : FKColoredResolvedUnitCross
        (sixVertexLoopDecoratedPairColored source.1))
  | fineRelated
      (target : SixVertexHorizontalDegreeTwoLoopHallTarget T middle grade)
      (related : SixVertexConfigurationPairTwoCycleFineRelated source.1.1
        target.1.1)

end StatMech.FrontierD
