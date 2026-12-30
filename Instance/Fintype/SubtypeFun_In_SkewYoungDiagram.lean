module
public import Theorem.Combinatorics.Young.LittlewoodRichardson
@[expose] public section


namespace AlgebraicCombinatorics

/-- The cells of a skew Young diagram form a finite type. -/
noncomputable instance skewYoungDiagram_fintype {N : ℕ} (lam mu : Fin N → ℕ) :
    Fintype (Subtype fun c : Fin N × ℕ => c ∈ skewYoungDiagram lam mu) :=
  (skewYoungDiagram_finite lam mu).fintype

end AlgebraicCombinatorics
