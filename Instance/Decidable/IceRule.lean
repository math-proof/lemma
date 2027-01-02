module
public import Theorem.StatisticalMechanics.Code.FrontierD.ScratchSixVertexAlignedFirstReturn.Part25


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierD/ScratchSixVertexAlignedFirstReturn.lean -/
namespace ScratchLocalRetieC

namespace FourByTwoBondAudit

instance (arrows : SixVertexArrows sixVertexFourByTwoTorus) :
    Decidable arrows.IceRule :=
  inferInstanceAs (Decidable (forall v, arrows.incomingCount v = 2))

end FourByTwoBondAudit
end ScratchLocalRetieC
