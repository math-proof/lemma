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
  IsOpen {x : F | Valued.v x < (1 : WithZero (Multiplicative ℤ))} := by
-- proof
  convert Valued.isOpen_ball (R := F) 1 using 1
  ext x
  simp [Valuation.restrict_lt_iff_lt_embedding]


-- created on 2026-10-25
-- updated on 2026-11-30
