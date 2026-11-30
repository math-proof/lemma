module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.ProjectionTheory.code.DilatedSumsetExpansion
open Pointwise ProjectionTheory
public section


/--
[dilated_sumset_subset_sumProductSet](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/DilatedSumsetExpansion.lean)
-/
@[path]
private lemma main
  {p : ℕ}
  [Fact (Nat.Prime p)]
  {A : Finset (ZMod p)}
  {t : ZMod p}
-- given
  (ht : t ∈ A) :
-- imply
  A + t • A ⊆ sumProductSet A := by
-- proof
  intro x hx
  simp only [Finset.mem_add, Finset.mem_smul_finset] at hx
  obtain ⟨a, ha, y, ⟨c, hc, rfl⟩, rfl⟩ := hx
  simp only [sumProductSet, Finset.mem_biUnion, Finset.mem_image]
  exact ⟨a, ha, t, ht, c, hc, rfl⟩


lemma ProjectionTheory.dilated_sumset_subset_sumProductSet
  {p : ℕ}
  [Fact (Nat.Prime p)]
  {A : Finset (ZMod p)}
  {t : ZMod p}
-- given
  (ht : t ∈ A) :
-- imply
  A + t • A ⊆ sumProductSet A :=
-- proof
  main ht


-- created on 2026-10-23
