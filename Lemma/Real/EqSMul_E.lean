module
public import Lemma.List.In_BilinInversions_ListB.is.Lt_0
open Finset BigOperators List CoxeterGroup


/--
[neg_e_eq_neg_one_smul_e](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/InversionMultiplication.lean)
-/
@[path]
private lemma main
  [DecidableEq B]
  [Fintype B]
  {s : B} :
-- imply
  (fun t => -e s t) = (-1 : ℝ) • e s := by
-- proof
  ext t
  simp [Pi.smul_apply, smul_eq_mul]

/--
[wordSigma_append_s_component_neg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/InversionMultiplication.lean)
-/
@[path]
private lemma word_sigma_append_aux
  [DecidableEq B]
  [Fintype B]
  {M : CoxeterMatrix B}
  {word : List B}
  {s : B} :
-- imply
  wordSigma M (word ++ [s]) (e s) s = -wordSigma M word (e s) s := by
-- proof
  rw [wordSigma_append, wordSigma_singleton, sigma_e_self, main, wordSigma_smul]
  simp [Pi.smul_apply, smul_eq_mul]

/--
[bilinInversions_append_toggle](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/InversionMultiplication.lean)
-/
@[path]
private lemma append_toggle_aux
  [DecidableEq B]
  [Fintype B]
  {M : CoxeterMatrix B}
  {word : List B}
  {s : B}
-- given
  (hne : wordSigma M word (e s) s ≠ 0) :
-- imply
  s ∈ bilinInversions M (word ++ [s]) ↔ s ∉ bilinInversions M word := by
-- proof
  rw [In_BilinInversions_ListB.is.Lt_0, In_BilinInversions_ListB.is.Lt_0]
  rw [word_sigma_append_aux]
  constructor
  ·
    intro h_neg_lt h_lt
    linarith
  ·
    intro h_not_lt
    have h_not_lt' : ¬ wordSigma M word (e s) s < 0 := h_not_lt
    have h_ge : wordSigma M word (e s) s ≥ 0 := le_of_not_gt h_not_lt'
    have hpos : wordSigma M word (e s) s > 0 := lt_of_le_of_ne h_ge (Ne.symm hne)
    linarith


-- created on 2026-10-23
-- updated on 2026-12-05
