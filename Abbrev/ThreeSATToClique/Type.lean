module
public import Abbrev.v1.Atlas.TheoryOfComputation.code.Clique
@[expose] public section


namespace ThreeSATToClique

/-- A 3CNF formula, represented as a list of 3-clauses (interpreted as their
conjunction). -/
abbrev ThreeCNF := List ThreeClause

end ThreeSATToClique
