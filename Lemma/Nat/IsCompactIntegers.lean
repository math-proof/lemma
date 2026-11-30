module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Notation.LocalGL2_Kirillov
public import Def.LocalGL2_Kirillov
public import Def.AutomorphicForm_ConstantTerm
public import Instance.NumberField_Completion_Finite
open scoped Classical LocalGL2_Kirillov
open AutomorphicForm IsDedekindDomain NumberField LocalGL2.Kirillov
public noncomputable section


@[path]
private lemma main
  {K : Type} [Field K] [NumberField K]
-- given
  (v : HeightOneSpectrum (𝓞 K)) :
-- imply
  IsCompact {x : F | Valued.v x ≤ 1} := by
-- proof
  convert NumberField.isCompactAdicCompletionIntegers K v using 1
  all_goals try rfl


-- created on 2026-10-25
-- updated on 2026-11-30
