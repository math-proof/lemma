module
public import Abbrev.Analysis.Misc.SI
@[expose] public section


/-- The SI system will be automatically installed as a global instance by any Lean file that imports this one.  This makes it difficult to use any competing {name}`UnitsSystem`
simultaneously, but that should be a rare use case. -/
instance instSI : UnitsSystem := SI
