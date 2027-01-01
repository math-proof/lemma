module
public import Mathlib
@[expose] public section


namespace AlgebraicCombinatorics.Determinants

/-- Helper: convert orderIsoOfFin to an embedding from Fin |P| to Fin m.
    This gives an order-preserving embedding that picks out the elements of P. -/
noncomputable def finsetOrderEmb {m : ℕ} (P : Finset (Fin m)) : Fin P.card ↪ Fin m :=
  (P.orderIsoOfFin rfl).toEmbedding.trans (Function.Embedding.subtype _)

end AlgebraicCombinatorics.Determinants
