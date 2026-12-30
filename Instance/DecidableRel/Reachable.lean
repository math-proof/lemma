module
public import Theorem.StatisticalMechanics.Code.FrontierA.GrahamFourColorBalancedCore.Part17
public import Def.StatisticalMechanics.Code.Ising.LebowitzPfisterReplicaOrbitRankFiveCounterexample.Part2
open scoped symmDiff
open Finset


public section

namespace StatMech.Ising

namespace LPRankFiveCounterexample

instance reachableDecidable (o : LPRankFiveCounterOrientation)
    (K : Finset LPRankFiveCounterSlot) : DecidableRel (reachable o K) := by
  intro u v
  unfold reachable component componentStep
  infer_instance

end LPRankFiveCounterexample
end StatMech.Ising
