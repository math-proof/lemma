module
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.BooleanFunctions.code.EdgeExpansion
open BooleanAnalysis Bool


public abbrev BooleanAnalysis.edgeExpansion_nonneg
  {n : ℕ}
  {A : Finset (Fin n → Bool)} :
-- imply
  0 ≤ edgeExpansion n A := by
-- proof
  unfold edgeExpansion
  split_ifs with h
  · exact le_refl 0
  ·
    apply div_nonneg
    · exact Nat.cast_nonneg _
    ·
      apply mul_nonneg
      · exact Nat.cast_nonneg _
      · exact Nat.cast_nonneg _

/--
[edgeExpansion_nonneg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/BooleanFunctions/code/EdgeExpansion.lean)
-/
@[path]
private lemma main
  {n : ℕ}
  {A : Finset (Fin n → Bool)} :
-- imply
  0 ≤ edgeExpansion n A := by
-- proof
  apply BooleanAnalysis.edgeExpansion_nonneg


-- created on 2026-10-23
-- updated on 2026-12-14
