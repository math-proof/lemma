module
public import Theorem.StatisticalMechanics.Code.FrontierD.ScratchSixVertexAlignedFirstReturn.Part25


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierD/ScratchSixVertexAlignedFirstReturn.lean -/
namespace ScratchLocalRetieC

namespace FourByTwoBondAudit

instance (first second : SixVertexArrows sixVertexFourByTwoTorus) :
    Decidable (SixVertexLocallyDegreeTwo first second) := by
  unfold SixVertexLocallyDegreeTwo
  infer_instance

end FourByTwoBondAudit
end ScratchLocalRetieC
