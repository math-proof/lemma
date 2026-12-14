import Initialize.Tactic.Attr.Basic
import Instance.Transpose.FunctionFin.FunctionFin_FunctionFin1
import Notation.Transpose
import Instance.Transpose.FunctionFin_FunctionFin1.FunctionFin
open scoped Transpose


@[path]
private lemma main
  {n : ℕ}
-- given
  (v : Fin n → α) :
-- imply
  vᵀᵀ = v := by
-- proof
  rfl


-- created on 2026-12-14
