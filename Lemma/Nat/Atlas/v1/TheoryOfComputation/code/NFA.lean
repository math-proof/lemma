module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.TheoryOfComputation.code.NFA
open Computability Set Sipser Sipser.NFA
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


variable {σ : Type*} [DecidableEq Q]
/--
[language_eq_toεNFA_accepts](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/NFA.lean)
underlying Mathlib `εNFA`. -/
@[path]
private lemma main (M : Sipser.NFA Q σ) :
  M.language = εNFA.accepts M.toεNFA :=
  rfl


public abbrev Sipser.NFA.language_eq_toεNFA_accepts := @_root_.main



/--
[language_isRegular](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/NFA.lean)
-/
@[path]
private lemma language_isRegular_path
  [DecidableEq Q]
  [Fintype Q]
  {M : Sipser.NFA Q σ} :
-- imply
  M.language.IsRegular := by
-- proof
  rw [main, Language.isRegular_iff]
  exact ⟨Set Q, inferInstance, M.toεNFA.toNFA.toDFA,
    by simp [εNFA.toNFA_correct, NFA.toDFA_correct]⟩

open Computability


/--
[language_isRegular](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/NFA.lean)
-/
public abbrev Sipser.NFA.language_isRegular := @_root_.language_isRegular_path


/--
[language_eq_to](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/NFA.lean)
-/
@[path]
private lemma language_eq_to_eq_path
  [DecidableEq Q]
  {M : Sipser.NFA Q σ} :
-- imply
  M.language = εNFA.accepts M.toεNFA := by
-- proof
  exact main M


-- created on 2026-10-23
-- updated on 2026-12-30