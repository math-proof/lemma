module
public import Theorem.StatisticalMechanics.Code.FK.SignOrthantTiling
open SimpleGraph
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option linter.style.openClassical false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option maxHeartbeats 1000000


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FK/SignOrthantTiling.lean -/
namespace StatMech

namespace FK

open ConfigSpace StatMech.Lattice

noncomputable instance sot_instDecidableRelRepGraph (V : Type) [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : (k : ℕ) → DecidableRel (sot_repGraph V G k).Adj
  | 0 => by unfold sot_repGraph; infer_instance
  | (k + 1) => by unfold sot_repGraph; exact Classical.decRel _

end FK
end StatMech
