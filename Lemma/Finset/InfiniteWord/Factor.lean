module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.Combinatorics.InfiniteWord.Factor
open InfiniteWord
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[factor_apply](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/InfiniteWord/Factor.lean)
-/
@[path]
private lemma main
  {u : ℕ → α}
  {k i : ℕ}
  {s : Fin k} :
-- imply
  factor u k i s = u (i + s) :=
-- proof
  rfl


/--
[factor_apply](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/InfiniteWord/Factor.lean)
-/
public abbrev InfiniteWord.factor_apply := @_root_.main


/--
[mem_factorSet](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/InfiniteWord/Factor.lean)
-/
@[path]
private lemma mem_factorSet_path
  {u : ℕ → α}
  {k : ℕ}
  {v : Fin k → α} :
-- imply
  v ∈ factorSet u k ↔ ∃ i, factor u k i = v :=
-- proof
  Iff.rfl


/--
[mem_factorSet](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/InfiniteWord/Factor.lean)
-/
public abbrev InfiniteWord.mem_factorSet := @_root_.mem_factorSet_path


/--
[initial_eq_factor_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/InfiniteWord/Factor.lean)
-/
@[path]
private lemma initial_eq_factor_zero_path
  {u : ℕ → α}
  {k : ℕ} :
-- imply
  initial u k = factor u k 0 :=
-- proof
  rfl


/--
[initial_eq_factor_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/InfiniteWord/Factor.lean)
-/
public abbrev InfiniteWord.initial_eq_factor_zero := @_root_.initial_eq_factor_zero_path


/--
[initial_mem_factorSet](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/InfiniteWord/Factor.lean)
-/
@[path]
private lemma initial_mem_factorSet_path
  {u : ℕ → α}
  {k : ℕ} :
-- imply
  initial u k ∈ factorSet u k :=
-- proof
  ⟨0, rfl⟩


/--
[initial_mem_factorSet](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/InfiniteWord/Factor.lean)
-/
public abbrev InfiniteWord.initial_mem_factorSet := @_root_.initial_mem_factorSet_path


/--
[finite_factorSet](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/InfiniteWord/Factor.lean)
-/
@[path]
private lemma finite_factorSet_path
  [Finite α]
  {u : ℕ → α}
  {k : ℕ} :
-- imply
  (factorSet u k).Finite :=
-- proof
  Set.toFinite _


/--
[finite_factorSet](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/InfiniteWord/Factor.lean)
-/
public abbrev InfiniteWord.finite_factorSet := @_root_.finite_factorSet_path


/--
[factorList_length](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/InfiniteWord/Factor.lean)
-/
@[path]
private lemma factorList_length_path
  {u : ℕ → α}
  {k i : ℕ} :
-- imply
  (factorList u k i).length = k := by
-- proof
  simp [factorList]


/--
[factorList_length](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/InfiniteWord/Factor.lean)
-/
public abbrev InfiniteWord.factorList_length := @_root_.factorList_length_path


/--
[isFactor_iff_exists_factorList](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/InfiniteWord/Factor.lean)
-/
@[path]
private lemma isFactor_iff_exists_factorList_path
  {w : List α}
  {u : ℕ → α} :
-- imply
  IsFactor w u ↔ ∃ i, factorList u w.length i = w :=
-- proof
  Iff.rfl


/--
[isFactor_iff_exists_factorList](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/InfiniteWord/Factor.lean)
-/
public abbrev InfiniteWord.isFactor_iff_exists_factorList := @_root_.isFactor_iff_exists_factorList_path


/--
[isNonemptyFactor_iff_exists_factorList](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/InfiniteWord/Factor.lean)
-/
@[path]
private lemma isNonemptyFactor_iff_exists_factorList_path
  {w : List α}
  {u : ℕ → α} :
-- imply
  IsNonemptyFactor w u ↔
    w ≠ [] ∧ ∃ i, factorList u w.length i = w := by
-- proof
  constructor
  · rintro ⟨hne, i, hi⟩
    refine ⟨hne, i, ?_⟩
    apply List.ext_getElem
    · simp
    · intro n h1 h2
      have hn : n < w.length := h2
      simp only [factorList, List.getElem_ofFn, main, hi n hn]
  · rintro ⟨hne, i, hi⟩
    refine ⟨hne, i, fun j hj => ?_⟩
    have h_congr : (factorList u w.length i)[j]? = w[j]? :=
      congrArg (fun l : List α => l[j]?) hi
    have h_factor : (factorList u w.length i)[j]? = some (u (i + j)) := by
      simp [factorList, hj, main]
    have h_w : w[j]? = some (w[j]'hj) := by
      simp [hj]
    have h_opt : some (w[j]'hj) = some (u (i + j)) := by
      calc
        some (w[j]'hj) = w[j]? := h_w.symm
        _ = (factorList u w.length i)[j]? := h_congr.symm
        _ = some (u (i + j)) := h_factor
    exact Option.some_inj.mp h_opt


/--
[isNonemptyFactor_iff_exists_factorList](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/InfiniteWord/Factor.lean)
-/
public abbrev InfiniteWord.isNonemptyFactor_iff_exists_factorList := @_root_.isNonemptyFactor_iff_exists_factorList_path


/--
[isNonemptyFactor_iff_isFactor_and_ne_nil](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/InfiniteWord/Factor.lean)
-/
@[path]
private lemma isNonemptyFactor_iff_isFactor_and_ne_nil_path
  {w : List α}
  {u : ℕ → α} :
-- imply
  IsNonemptyFactor w u ↔ w ≠ [] ∧ IsFactor w u := by
-- proof
  rw [isNonemptyFactor_iff_exists_factorList_path, isFactor_iff_exists_factorList_path]


/--
[isNonemptyFactor_iff_isFactor_and_ne_nil](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/InfiniteWord/Factor.lean)
-/
public abbrev InfiniteWord.isNonemptyFactor_iff_isFactor_and_ne_nil := @_root_.isNonemptyFactor_iff_isFactor_and_ne_nil_path


/--
[isFactor_nil](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/InfiniteWord/Factor.lean)
-/
@[path]
private lemma isFactor_nil_path
  {u : ℕ → α} :
-- imply
  IsFactor [] u :=
-- proof
⟨0, by simp [factorList]⟩


/--
[isFactor_nil](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/InfiniteWord/Factor.lean)
-/
public abbrev InfiniteWord.isFactor_nil := @_root_.isFactor_nil_path


/--
[not_isNonemptyFactor_nil](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/InfiniteWord/Factor.lean)
-/
@[path]
private lemma not_isNonemptyFactor_nil_path
  {u : ℕ → α} :
-- imply
  ¬IsNonemptyFactor [] u := by
-- proof
  simp [IsNonemptyFactor]


/--
[not_isNonemptyFactor_nil](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/InfiniteWord/Factor.lean)
-/
public abbrev InfiniteWord.not_isNonemptyFactor_nil := @_root_.not_isNonemptyFactor_nil_path


/--
[isFactor_ofFn_iff_mem_factorSet](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/InfiniteWord/Factor.lean)
-/
@[path]
private lemma isFactor_ofFn_iff_mem_factorSet_path
  {k : ℕ}
  {v : Fin k → α}
  {u : ℕ → α} :
-- imply
  IsFactor (List.ofFn v) u ↔ v ∈ factorSet u k := by
-- proof
  rw [isFactor_iff_exists_factorList_path, mem_factorSet_path]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    have hi' : (fun j : Fin k => u (i + j)) = v := by
      simpa [factorList] using hi
    change (fun j : Fin k => u (i + j)) = v
    exact hi'
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    have hi' : (fun j : Fin k => u (i + j)) = v := by
      change (fun j : Fin k => u (i + j)) = v at hi
      exact hi
    simpa [factorList] using congrArg List.ofFn hi'


-- created on 2026-10-20
-- updated on 2026-12-30