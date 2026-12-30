module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.InformationTheory.HammingExpansion
open Hamming
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[mem_expansion](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/InformationTheory/HammingExpansion.lean)
-/
@[path]
private lemma main
  [Fintype ι] [DecidableEq ι] [Fintype F] [DecidableEq F]
  {A : Finset (ι → F)}
  {x : ι → F}
  {t : ℕ} :
-- imply
  x ∈ expansion A t ↔ ∃ a ∈ A, hammingDist x a ≤ t := by
-- proof
  simp only [expansion, Finset.mem_biUnion, mem_ball, hammingDist_comm]


/--
[mem_expansion](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/InformationTheory/HammingExpansion.lean)
-/
public abbrev Hamming.mem_expansion := @_root_.main


/--
[mem_expansion_of_mem](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/InformationTheory/HammingExpansion.lean)
-/
@[path]
private lemma mem_expansion_of_mem_path
  [Fintype ι] [DecidableEq ι] [Fintype F] [DecidableEq F]
  {A : Finset (ι → F)}
  {x a : ι → F}
  {t : ℕ}
-- given
  (ha : a ∈ A)
  (h : hammingDist x a ≤ t) :
-- imply
  x ∈ expansion A t :=
-- proof
  mem_expansion.mpr ⟨a, ha, h⟩


/--
[mem_expansion_of_mem](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/InformationTheory/HammingExpansion.lean)
-/
public abbrev Hamming.mem_expansion_of_mem := @_root_.mem_expansion_of_mem_path


/--
[expansion_empty](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/InformationTheory/HammingExpansion.lean)
-/
@[path]
private lemma expansion_empty_path
  [Fintype ι] [DecidableEq ι] [Fintype F] [DecidableEq F]
  {t : ℕ} :
-- imply
  expansion (∅ : Finset (ι → F)) t = ∅ := by
-- proof
  simp [expansion]


/--
[expansion_empty](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/InformationTheory/HammingExpansion.lean)
-/
public abbrev Hamming.expansion_empty := @_root_.expansion_empty_path


/--
[expansion_singleton](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/InformationTheory/HammingExpansion.lean)
-/
@[path]
private lemma expansion_singleton_path
  [Fintype ι] [DecidableEq ι] [Fintype F] [DecidableEq F]
  {a : ι → F}
  {t : ℕ} :
-- imply
  expansion {a} t = ball a t := by
-- proof
  simp [expansion]


/--
[expansion_singleton](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/InformationTheory/HammingExpansion.lean)
-/
public abbrev Hamming.expansion_singleton := @_root_.expansion_singleton_path


/--
[subset_expansion_self](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/InformationTheory/HammingExpansion.lean)
-/
@[path]
private lemma subset_expansion_self_path
  [Fintype ι] [DecidableEq ι] [Fintype F] [DecidableEq F]
  {A : Finset (ι → F)}
  {t : ℕ} :
-- imply
  A ⊆ expansion A t := by
-- proof
  intro x hx
  rw [main]
  exact ⟨x, hx, by simp [hammingDist_self]⟩


/--
[subset_expansion_self](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/InformationTheory/HammingExpansion.lean)
-/
public abbrev Hamming.subset_expansion_self := @_root_.subset_expansion_self_path


/--
[expansion_mono](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/InformationTheory/HammingExpansion.lean)
-/
@[path]
private lemma expansion_mono_path
  [Fintype ι] [DecidableEq ι] [Fintype F] [DecidableEq F]
  {A B : Finset (ι → F)}
  {t : ℕ}
-- given
  (h : A ⊆ B) :
-- imply
  expansion A t ⊆ expansion B t := by
-- proof
  intro x hx
  rw [main] at hx ⊢
  obtain ⟨a, ha, hdist⟩ := hx
  exact ⟨a, h ha, hdist⟩


/--
[expansion_mono](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/InformationTheory/HammingExpansion.lean)
-/
public abbrev Hamming.expansion_mono := @_root_.expansion_mono_path


/--
[isBall_ball](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/InformationTheory/HammingExpansion.lean)
-/
@[path]
private lemma isBall_ball_path
  [Fintype ι] [DecidableEq ι] [Fintype F] [DecidableEq F]
  {c : ι → F}
  {e : ℕ} :
-- imply
  IsBall (ball c e : Finset (ι → F)) :=
-- proof
  ⟨c, e, rfl⟩


-- created on 2026-10-20
-- updated on 2026-12-30