module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.ModularForms.JacobiTheta.Ramanujan
open MetaMathlibExt
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[ramanujanThetaTerm_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/ModularForms/JacobiTheta/Ramanujan.lean)
-/
@[path]
private lemma main
  {a b : ℂ} :
-- imply
  ramanujanThetaTerm a b 0 = 1 := by
-- proof
  simp [ramanujanThetaTerm]


/--
[ramanujanThetaTerm_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/ModularForms/JacobiTheta/Ramanujan.lean)
-/
public abbrev MetaMathlibExt.ramanujanThetaTerm_zero := @_root_.main


/--
[ramanujanThetaTerm_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/ModularForms/JacobiTheta/Ramanujan.lean)
-/
@[path]
private lemma ramanujanThetaTerm_one_path
  {a b : ℂ} :
-- imply
  ramanujanThetaTerm a b 1 = a := by
-- proof
  simp [ramanujanThetaTerm]


/--
[ramanujanThetaTerm_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/ModularForms/JacobiTheta/Ramanujan.lean)
-/
public abbrev MetaMathlibExt.ramanujanThetaTerm_one := @_root_.ramanujanThetaTerm_one_path


/--
[ramanujanThetaTerm_neg_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/ModularForms/JacobiTheta/Ramanujan.lean)
-/
@[path]
private lemma ramanujanThetaTerm_neg_one_path
  {a b : ℂ} :
-- imply
  ramanujanThetaTerm a b (-1) = b := by
-- proof
  simp [ramanujanThetaTerm]


/--
[ramanujanThetaTerm_neg_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/ModularForms/JacobiTheta/Ramanujan.lean)
-/
public abbrev MetaMathlibExt.ramanujanThetaTerm_neg_one := @_root_.ramanujanThetaTerm_neg_one_path


/--
[ramanujanThetaTerm_neg](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/ModularForms/JacobiTheta/Ramanujan.lean)
-/
@[path]
private lemma ramanujanThetaTerm_neg_path
  (a b : ℂ)
  (n : ℤ) :
-- imply
  ramanujanThetaTerm a b (-n) = ramanujanThetaTerm b a n := by
-- proof
  unfold ramanujanThetaTerm
  have h₁ : (-n) * (-n + 1) / (2 : ℤ) = n * (n - 1) / 2 := by
    rw [show (-n) * (-n + 1) = n * (n - 1) by ring]
  have h₂ : (-n) * (-n - 1) / (2 : ℤ) = n * (n + 1) / 2 := by
    rw [show (-n) * (-n - 1) = n * (n + 1) by ring]
  rw [h₁, h₂, mul_comm]


/--
[ramanujanThetaTerm_neg](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/ModularForms/JacobiTheta/Ramanujan.lean)
-/
public abbrev MetaMathlibExt.ramanujanThetaTerm_neg := @_root_.ramanujanThetaTerm_neg_path


/--
[ramanujanTheta_summable_symm](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/ModularForms/JacobiTheta/Ramanujan.lean)
-/
@[path]
private lemma ramanujanTheta_summable_symm_path
  (a b : ℂ) :
-- imply
  Summable (ramanujanThetaTerm a b) ↔ Summable (ramanujanThetaTerm b a) := by
-- proof
  constructor
  · intro hab
    have h := (Equiv.neg ℤ).summable_iff.mpr hab
    simpa [Function.comp_def, ramanujanThetaTerm_neg_path] using h
  · intro hba
    have h := (Equiv.neg ℤ).summable_iff.mpr hba
    simpa [Function.comp_def, ramanujanThetaTerm_neg_path] using h


/--
[ramanujanTheta_summable_symm](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/ModularForms/JacobiTheta/Ramanujan.lean)
-/
public abbrev MetaMathlibExt.ramanujanTheta_summable_symm := @_root_.ramanujanTheta_summable_symm_path


/--
[ramanujanThetaRaw_symm](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/ModularForms/JacobiTheta/Ramanujan.lean)
-/
@[path]
private lemma ramanujanThetaRaw_symm_path
  (a b : ℂ) :
-- imply
  ramanujanThetaRaw a b = ramanujanThetaRaw b a := by
-- proof
  unfold ramanujanThetaRaw
  have h : ∀ n : ℤ, ramanujanThetaTerm a b n = ramanujanThetaTerm b a (-n) :=
    fun n => (ramanujanThetaTerm_neg_path b a n).symm
  calc
    ∑' n : ℤ, ramanujanThetaTerm a b n =
      ∑' n : ℤ, ramanujanThetaTerm b a (-n) := by simp_rw [h]
    _ = ∑' n : ℤ, ramanujanThetaTerm b a n :=
      Equiv.tsum_eq (Equiv.neg ℤ) (fun n => ramanujanThetaTerm b a n)


/--
[ramanujanThetaRaw_symm](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/ModularForms/JacobiTheta/Ramanujan.lean)
-/
public abbrev MetaMathlibExt.ramanujanThetaRaw_symm := @_root_.ramanujanThetaRaw_symm_path


/--
[ramanujanTheta_symm](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/ModularForms/JacobiTheta/Ramanujan.lean)
-/
@[path]
private lemma ramanujanTheta_symm_path
  {a b : ℂ}
-- given
  (h : Summable (ramanujanThetaTerm a b)) :
-- imply
  ramanujanTheta a b h =
    ramanujanTheta b a ((ramanujanTheta_summable_symm_path a b).mp h) := by
-- proof
  simpa [ramanujanTheta] using ramanujanThetaRaw_symm_path a b


/--
[ramanujanTheta_symm](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/ModularForms/JacobiTheta/Ramanujan.lean)
-/
public abbrev MetaMathlibExt.ramanujanTheta_symm := @_root_.ramanujanTheta_symm_path


/--
[not_summable_ramanujanThetaTerm_one_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/ModularForms/JacobiTheta/Ramanujan.lean)
-/
@[path]
private lemma not_summable_ramanujanThetaTerm_one_one_path
  :
-- imply
  ¬Summable (ramanujanThetaTerm 1 1) := by
-- proof
  intro h
  have hnorm : Summable (fun _ : ℤ => (1 : ℝ)) := by
    simpa [ramanujanThetaTerm] using h.norm
  exact @not_finite ℤ inferInstance (Finite.of_summable_const zero_lt_one hnorm)


/--
[not_summable_ramanujanThetaTerm_one_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/ModularForms/JacobiTheta/Ramanujan.lean)
-/
public abbrev MetaMathlibExt.not_summable_ramanujanThetaTerm_one_one := @_root_.not_summable_ramanujanThetaTerm_one_one_path


/--
[ramanujanThetaRaw_one_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/ModularForms/JacobiTheta/Ramanujan.lean)
-/
@[path]
private lemma ramanujanThetaRaw_one_one_path
  :
-- imply
  ramanujanThetaRaw 1 1 = 0 := by
-- proof
  exact tsum_eq_zero_of_not_summable not_summable_ramanujanThetaTerm_one_one_path


-- created on 2026-10-20
-- updated on 2026-12-30