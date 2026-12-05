module
public import Initialize.Tactic.Attr.Basic
public import Theorem.v1.Atlas.Buildings.code.CoxeterGroup.SimpleReflectionInversions
open Finset BigOperators CoxeterGroup


/--
[sigma_e_other_t_component'](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/InversionSet.lean)
-/
@[path]
private lemma main
  [DecidableEq B] [Fintype B]
  {M : CoxeterMatrix B} {s t : B}
-- given
  (hst : s ≠ t) :
-- imply
  sigma M s (e t) t = 1 := by
-- proof
  simp only [sigma, e, Pi.single_apply]
  simp only [ite_true, Ne.symm hst, ite_false]
  ring

/--
[s_in_bilinInversions_singleton](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/InversionSet.lean)
-/
@[path]
private lemma s_in_bilin_inversions_singleton_aux
  [DecidableEq B] [Fintype B]
  {M : CoxeterMatrix B} {s : B} :
-- imply
  s ∈ bilinInversions M [s] := by
-- proof
  simp only [bilinInversions, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [wordSigma_singleton, sigma_e_self]
  simp only [e, Pi.single_apply, neg_lt_zero]
  norm_num

/--
[t_not_in_bilinInversions_singleton](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/InversionSet.lean)
-/
@[path]
private lemma t_not_in_bilin_inversions_singleton_aux
  [DecidableEq B] [Fintype B]
  {M : CoxeterMatrix B} {s t : B}
-- given
  (hst : s ≠ t) :
-- imply
  t ∉ bilinInversions M [s] := by
-- proof
  simp only [bilinInversions, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
  rw [wordSigma_singleton, main hst]
  norm_num

/--
[bilinInversions_singleton](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/SimpleReflectionInversions.lean)
-/
@[path]
private lemma bilin_inversions_singleton_aux
  [DecidableEq B] [Fintype B]
  {M : CoxeterMatrix B} {s : B} :
-- imply
  bilinInversions M [s] = {s} := by
-- proof
  ext t
  simp only [Finset.mem_singleton]
  constructor
  ·
    intro ht
    by_contra hne
    exact t_not_in_bilin_inversions_singleton_aux (Ne.symm hne) ht
  ·
    intro ht
    subst ht
    exact s_in_bilin_inversions_singleton_aux

/--
[wordSigma_append_s_neg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/SimpleReflectionInversions.lean)
-/
@[path]
private lemma word_sigma_append_s_neg_aux
  [DecidableEq B] [Fintype B]
  {M : CoxeterMatrix B} {word : List B} {s : B} :
-- imply
  wordSigma M (word ++ [s]) (e s) = fun t => -wordSigma M word (e s) t :=
-- proof
  CoxeterGroup.wordSigma_append_s_neg M word s


-- created on 2026-10-24
-- updated on 2026-12-05
