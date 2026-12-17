import Initialize.Tactic.Attr.Basic
import Instance.Coe.FunctionFin.FunctionFin1FunctionFin
import Instance.Transpose.FunctionFin_Function.FunctionFin_Function
import Notation.Transpose
open scoped Transpose


@[path]
private lemma main
  {n : ℕ}
-- given
  (v : Fin n → α) :
-- imply
  (((v : Fin n → α) : Fin 1 → Fin n → α)ᵀ)ᵀ =
    ((v : Fin n → α) : Fin 1 → Fin n → α) := by
-- proof
  rfl


-- created on 2026-12-14
-- updated on 2026-12-17
