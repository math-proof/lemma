import Mathlib
import Initialize.Tactic.Attr.Basic
open Finset BigOperators


/--
[exists_indepSet_of_sum_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProbabilisticMethodsInCombinatorics/code/Chapter2/IndependentSets.lean)
-/
@[path]
private lemma exists_indepSet_of_sum_le
  [Fintype V]
  [DecidableEq V]
  {G : SimpleGraph V}
  [DecidableRel G.Adj]
  {S : Finset V} :
-- imply
  ∃ I : Finset V, I ⊆ S ∧ G.IsIndepSet (↑I : Set V) ∧ ∑ v ∈ S, (1 : ℚ) / ((G.degree v : ℚ) + 1) ≤ ↑I.card := by
-- proof
  sorry
private lemma caro_wei
  [Fintype V]
  [DecidableEq V]
  {G : SimpleGraph V}
  [DecidableRel G.Adj] :
-- imply
  ∃ I : Finset V, G.IsIndepSet (↑I : Set V) ∧ ∑ v : V, (1 : ℚ) / ((G.degree v : ℚ) + 1) ≤ ↑I.card := by
-- proof
  sorry
private lemma sum_compl_deg_eq
  [Fintype V]
  [DecidableEq V]
  {G : SimpleGraph V}
  [DecidableRel G.Adj] :
-- imply
  ∑ v : V, (1 : ℚ) / ((Gᶜ.degree v : ℚ) + 1) = ∑ v : V, (1 : ℚ) / ((Fintype.card V : ℚ) - (G.degree v : ℚ)) := by
-- proof
  congr 1
  ext v
  congr 1
  have h := G.degree_compl v
  have hlt := G.degree_lt_card_verts v
  have hle : G.degree v ≤ Fintype.card V - 1 := Nat.le_sub_one_of_lt hlt
  rw [h]
  have h3 : (↑(Fintype.card V - 1 - G.degree v) : ℚ) = (Fintype.card V : ℚ) - 1 - (G.degree v : ℚ) := by
    rw [Nat.cast_sub hle, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (by omega))]
    simp [Nat.cast_one]
  linarith

/--
[caro_wei_clique](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProbabilisticMethodsInCombinatorics/code/Chapter2/IndependentSets.lean)
-/
@[path]
private lemma caro_wei_clique
  [Fintype V]
  [DecidableEq V]
  {G : SimpleGraph V}
  [DecidableRel G.Adj] :
-- imply
  ∃ C : Finset V, G.IsClique (↑C : Set V) ∧ ∑ v : V, (1 : ℚ) / ((Fintype.card V : ℚ) - (G.degree v : ℚ)) ≤ ↑C.card := by
-- proof
  sorry


-- created on 2026-10-23
-- updated on 2026-12-31
