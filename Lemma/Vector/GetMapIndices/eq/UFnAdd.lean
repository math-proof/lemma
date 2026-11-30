import Lemma.Vector.GetIndices.eq.Add
import Lemma.Vector.GetMap.eq.UFnGet
open Vector


@[path]
private lemma main
  {j n : ℕ}
-- given
  (f : ℕ → α)
  (i : Fin ((⟨j, n + j, 1⟩ : Slice).length (n + j))) :
-- imply
  ((List.Vector.indices ⟨j, n + j, 1⟩ (n + j)).map fun i : Fin (n + j) => f i)[i] = f (i + j) := by
-- proof
  have := GetIndices.eq.Add j n i
  simp_all

@[path]
private lemma coe
  {j n : ℕ}
-- given
  (f : ℕ → α)
  (i : Fin ((⟨j, (n + j : ℕ), 1⟩ : Slice).length (n + j))) :
-- imply
  ((List.Vector.indices ⟨j, (n + j : ℕ), 1⟩ (n + j)).map fun i : Fin (n + j) => f i)[i] = f (i + j) := by
-- proof
  apply main

@[path]
private lemma Fun
  {j n : ℕ}
-- given
  (f : ℕ → α)
  (i : Fin ((⟨j, n + j, 1⟩ : Slice).length (n + j))) :
-- imply
  ((Slice.indices ⟨j, n + j, 1⟩ (n + j)).map fun t : Fin (n + j) => f t)[i] = f (i + j) := by
-- proof
  have hv := main f i
  simpa [Slice.indices, Function.map, GetElem.getElem] using hv

@[path]
private lemma Fun_coe
  {j n : ℕ}
-- given
  (f : ℕ → α)
  (i : Fin ((⟨j, (n + j : ℕ), 1⟩ : Slice).length (n + j))) :
-- imply
  ((Slice.indices ⟨j, (n + j : ℕ), 1⟩ (n + j)).map fun t : Fin (n + j) => f t)[i] = f (i + j) := by
-- proof
  apply Fun


-- created on 2025-05-23
-- updated on 2026-11-30
