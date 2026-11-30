module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Notation.LocalGL2_Kirillov
public import Def.LocalGL2_Kirillov
public import Def.AutomorphicForm_ConstantTerm
public import Instance.NumberField_Completion_Finite
public import Theorem.Complex.isOpen_radiusBall
open scoped Classical LocalGL2_Kirillov
open AutomorphicForm IsDedekindDomain NumberField LocalGL2.Kirillov Complex
public noncomputable section


@[path]
private lemma main
  {K : Type} [Field K] [NumberField K]
-- given
  (v : HeightOneSpectrum (𝓞 K))
  (y : F)
  (r : Γ) :
-- imply
  {x : F | Valued.v (x - y) < (r : WithZero (Multiplicative ℤ))} ∈ nhds y :=
-- proof
  ((Complex.isOpen_radiusBall v r).preimage (continuous_id.sub continuous_const)).mem_nhds (by simp)


-- created on 2026-10-25
-- updated on 2026-11-30
