module
public import Def.Combinatorics.Enumerative.QBinomialFormulas
@[expose] public section


namespace AlgebraicCombinatorics.QBinomialRec

instance instDecidablePartitionsInBoxExact {size k m : ℕ} (p : Nat.Partition size) :
    Decidable (p.parts.card = k ∧ partitionLargestPartLeq p m) :=
  inferInstanceAs (Decidable (p.parts.card = k ∧ (∀ i ∈ p.parts, i ≤ m)))

end AlgebraicCombinatorics.QBinomialRec
