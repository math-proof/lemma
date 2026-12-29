import Def.Matrix_Fin.MatrixFin_FinAdd.Matrix_Fin
import Initialize.Tactic.Attr.Basic
import Instance.GetElem.FunctionFin.Nat.Type.Fun_Lt
import Instance.GetElem.MatrixFin.Nat.Function.Fun_Lt
import Syntax.Term.Pow_Prod
import Syntax.Term.Stack
open scoped Matrix


/-- Concatenate two matrices by selecting the left or right block at each column. -/
@[path]
private lemma main
  {m n₀ n₁ : ℕ}
-- given
  (X₀ : α ^ (m × n₀))
  (X₁ : α ^ (m × n₁)) :
-- imply
  ([i < m] [j < n₀ + n₁]
    if h : (j : ℕ) < n₀ then X₀[i][j]'h else X₁[i][(j : ℕ) - n₀]'(by omega)) =
    Matrix.hstack X₀ X₁ :=
-- proof
  rfl


-- created on 2026-10-07
-- updated on 2026-12-29
