module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.Combinatorics.Enumerative.JosephusFunction
open MetaMathlibExt
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[josephus_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/JosephusFunction.lean)
-/
@[path]
private lemma main
  {k : Nat}
-- given
  (hk : 2 ≤ k) :
-- imply
  josephus k 1 = 1 := by
-- proof
  simp only [josephus]
  omega


/--
[josephus_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/JosephusFunction.lean)
-/
public abbrev MetaMathlibExt.josephus_one := @_root_.main


/--
[josephus_succ](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/JosephusFunction.lean)
-/
@[path]
private lemma josephus_succ_path
  {k n : Nat}
-- given
  (hk : 2 ≤ k)
  (hn : 1 ≤ n) :
-- imply
  josephus k (n + 1) = ((josephus k n + k - 1) % (n + 1)) + 1 := by
-- proof
  simp only [josephus]


/--
[josephus_succ](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/JosephusFunction.lean)
-/
public abbrev MetaMathlibExt.josephus_succ := @_root_.josephus_succ_path


/--
[josephus_range](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/JosephusFunction.lean)
-/
@[path]
private lemma josephus_range_path
  {k n : Nat}
-- given
  (hk : 2 ≤ k)
  (hn : 1 ≤ n) :
-- imply
  1 ≤ josephus k n ∧ josephus k n ≤ n := by
-- proof
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h : josephus k (m + 1) = ((josephus k m + k - 1) % (m + 1)) + 1 := by
    simp only [josephus]
  rw [h]
  constructor
  · omega
  · have hpos : 0 < m + 1 := by omega
    have hmod : (josephus k m + k - 1) % (m + 1) < m + 1 :=
      Nat.mod_lt _ hpos
    omega


-- created on 2026-10-20
-- updated on 2026-12-30