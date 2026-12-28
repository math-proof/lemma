module

public import Theorem.StatisticalMechanics.Code.FrontierA.Z2GaugeIsingAdapter
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Abbrev.StatisticalMechanics.Code.FrontierA.Z2GaugeThinBox

public section

namespace StatMech.FrontierA

noncomputable section

instance thinBoxAdjDecidable (n : ℕ) :
    DecidableRel (thinBoxDualGraph n).Adj := Classical.decRel _

end
end StatMech.FrontierA
