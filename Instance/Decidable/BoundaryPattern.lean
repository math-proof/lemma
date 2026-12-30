module
public import Theorem.StatisticalMechanics.Code.FrontierA.GrahamFourColorBalancedCore.Part17
public import Def.StatisticalMechanics.Code.Ising.LebowitzPfisterReplicaOrbitRankFiveCounterexample.Part3
open scoped symmDiff
open Finset


public section

namespace StatMech.Ising

namespace LPRankFiveCounterexample

instance boundaryPatternDecidable (o : LPRankFiveCounterOrientation)
    (A B : Finset LPRankFiveCounterVertex)
    (c : LPRankFiveCounterColoring) : Decidable (boundaryPattern o A B c) := by
  unfold boundaryPattern sources colorClass
  infer_instance

end LPRankFiveCounterexample
end StatMech.Ising
