module
public import Abbrev.v1.Atlas.TheoryOfComputation.code.Clique.Part2
@[expose] public section


namespace ThreeSATToClique

/-- Tape alphabet used to encode either a 3SAT instance or a CLIQUE instance
on a single Turing-machine tape. The symbol `sat φ` represents an encoded
3CNF formula `φ`, and `clique φ` represents the encoded CLIQUE instance
`⟨reductionGraph φ, |φ|⟩`. -/
public inductive SATCliqueSymbol where
  | sat (φ : ThreeCNF) : SATCliqueSymbol
  | clique (φ : ThreeCNF) : SATCliqueSymbol

end ThreeSATToClique
