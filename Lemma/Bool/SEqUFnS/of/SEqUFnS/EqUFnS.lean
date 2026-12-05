import Theorem.SEq.IffSEqS
import Theorem.SEq.SEq.Type
import Theorem.SEq.SEq.SEq
import Theorem.SEq.Eq_CastCongrArg_SymmLeft
import Theorem.SEq.EqCastCongrArg_Left
import Theorem.NotSEq.NotSEq
import Theorem.NotHEq.NotHEq
import Initialize.Tactic.Attr.Basic


@[path]
private lemma mpr
  {Vector : α → Sort v}
  {f f' : ι → β}
  {p : β → Vector n}
  {g : ι → Vector m}
-- given
  (h₀ : f i = f' i)
  (h₁ : p (f' i) ≃ g i) :
-- imply
  p (f i) ≃ g i := by
-- proof
  simp [SEq] at *
  simp_all


@[path]
private lemma main
  {Vector : α → Sort v}
  {f f' : ι → β}
  {p : β → Vector n}
  {g : ι → Vector m}
-- given
  (h₀ : f i = f' i)
  (h₁ : p (f i) ≃ g i) :
-- imply
  p (f' i) ≃ g i := by
-- proof
  simp [SEq] at *
  simp_all


-- created on 2025-05-23
