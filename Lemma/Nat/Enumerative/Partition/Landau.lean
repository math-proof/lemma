import Mathlib
import Initialize.Tactic.Attr.Basic
import Def.Combinatorics.Enumerative.Partition.Landau
open Nat Nat.Partition


/--
[partsLCM_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/Partition/Landau.lean)
-/
@[path]
private lemma main
  {p : Nat.Partition 0} :
-- imply
  p.partsLCM = 1 := by
-- proof
  simp [partsLCM]

/--
[partsLCM_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/Partition/Landau.lean)
-/
@[path]
private lemma partsLCM_one
  {p : Nat.Partition 1} :
-- imply
  p.partsLCM = 1 := by
-- proof
  simp [partsLCM]

/--
[Partition.partsLCM_le_landauFunction](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/Partition/Landau.lean)
-/
@[path]
private lemma partsLCM_le_landauFunction
  {n : ℕ}
  {p : n.Partition} :
-- imply
  p.partsLCM ≤ landauFunction n :=
-- proof
  Finset.le_sup (Finset.mem_univ p)

/--
[exists_partition_partsLCM_eq_landauFunction](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/Partition/Landau.lean)
-/
@[path]
private lemma exists_partition_partsLCM_eq_landauFunction
  {n : ℕ} :
-- imply
  ∃ p : n.Partition, p.partsLCM = landauFunction n := by
-- proof
  obtain ⟨p, _, hp⟩ := (Finset.univ : Finset n.Partition).exists_mem_eq_sup
    ⟨Partition.indiscrete n, Finset.mem_univ _⟩ Partition.partsLCM
  exact ⟨p, hp.symm⟩

/--
[landauFunction_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/Partition/Landau.lean)
-/
@[path]
private lemma landauFunction_zero
  :
-- imply
  landauFunction 0 = 1 := by
-- proof
  simp [landauFunction, partsLCM]

/--
[landauFunction_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/Partition/Landau.lean)
-/
@[path]
private lemma landauFunction_one
  :
-- imply
  landauFunction 1 = 1 := by
-- proof
  simp [landauFunction, partsLCM]


-- created on 2026-10-20
-- updated on 2026-12-27
