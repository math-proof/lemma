module
public import Theorem.Combinatorics.Enumerative.QBinomialFormulas.Part5
@[expose] public section
open AlgebraicCombinatorics.QBinomialRec


noncomputable def Nat.conjugatePartition'
    (m : ℕ) (p : Nat.Partition m) : Nat.Partition m :=
  let μ := partitionToYoungDiagram' m p
  have hcard : μ.transpose.card = m := by
    rw [transpose_card', partitionToYoungDiagram_card']
  have hsum : μ.transpose.rowLens.sum = m := by
    rw [← youngDiagram_card_eq_rowLens_sum, hcard]
  ⟨μ.transpose.rowLens, fun hi => μ.transpose.pos_of_mem_rowLens _ hi, by
    rw [Multiset.sum_coe]
    exact hsum⟩
