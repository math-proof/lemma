module
public import Def.StatisticalMechanics.Code.FK.BoxCrossGraph.Part3
@[expose] public section


namespace StatMech.FK

abbrev AnnulusVert (d n : ℕ) : Type := {v : boxVerts d (n+1) // ¬ IsInnerVert d n v}

end StatMech.FK
