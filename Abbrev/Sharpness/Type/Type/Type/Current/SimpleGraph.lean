module
public import Def.StatisticalMechanics.Code.Sharpness.RandomCurrent.Part5
@[expose] public section


namespace StatMech.Sharpness

abbrev IsBackbonePath {V : Type*} (G : SimpleGraph V) (n : Current V) (x y : V) : Type _ :=
  (oddSubgraph G n).Path x y

end StatMech.Sharpness
