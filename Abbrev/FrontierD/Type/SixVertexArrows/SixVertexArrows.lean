module
public import Def.StatisticalMechanics.Code.FrontierD.SixVertexDisagreementDecomposition
public import Theorem.StatisticalMechanics.Code.FrontierD.SixVertexDisagreementComponentCType.Part3
public import Theorem.StatisticalMechanics.Code.FrontierD.FKMedialLoopTopology.Part4
public import Def.StatisticalMechanics.Code.FrontierD.FKRectTorusMedial.Part5
public import Mathlib.Algebra.Group.End
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Factors
public import Theorem.StatisticalMechanics.Code.FrontierD.SixVertexDegreeTwoDisagreementStrand.Part3
@[expose] public section


namespace StatMech.FrontierD

abbrev SixVertexDisagreementDart
    {T : EvenTorus} (omega eta : SixVertexArrows T) :=
  {d : SixVertexTorusDart T //
    sixVertexTorusEdgeDisagrees omega eta (sixVertexTorusDartEdge T d)}

end StatMech.FrontierD


namespace StatMech.FrontierD

abbrev SixVertexDisagreementEdge
    {T : EvenTorus} (omega eta : SixVertexArrows T) :=
  {e : SixVertexTorusEdge T // sixVertexTorusEdgeDisagrees omega eta e}

abbrev SixVertexOrientedDisagreementDart
    {T : EvenTorus} (omega eta : SixVertexArrows T) :=
  {d : SixVertexDisagreementDart omega eta //
    sixVertexLocalIncomingPattern omega d.1.1 d.1.2 = true}

abbrev SixVertexPairCTypeSite
    {T : EvenTorus} (omega eta : SixVertexArrows T) :=
  {x : Bool × T.Vertex //
    (if x.1 then eta else omega).IsCType x.2}

end StatMech.FrontierD
