module
public import Def.v1.Atlas.TheoryOfComputation.code.Tableau
@[expose] public section


namespace TuringMachine

/-- Alternative name for `IsLegalWindow`: a legal 6-tuple `(a, b, c, d, e, f)` describing a 2×3 window. -/
abbrev IsLegalSextuple := @IsLegalWindow

end TuringMachine
