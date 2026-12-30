module
public import Theorem.StatisticalMechanics.Code.FrontierA.GrahamFourColorBalancedCore.Part17
public import Def.StatisticalMechanics.Code.Ising.LebowitzPfisterReplicaOrbitRankFiveCounterexample.Part3
open scoped symmDiff
open Finset


public section

namespace StatMech.Ising

namespace LPRankFiveCounterexample

instance patternDecidable (o : LPRankFiveCounterOrientation)
    (A B : Finset LPRankFiveCounterVertex)
    (c : LPRankFiveCounterColoring) : Decidable (pattern o A B c) := by
  unfold pattern boundaryPattern sources colorClass rowClass
  infer_instance

end LPRankFiveCounterexample
end StatMech.Ising
