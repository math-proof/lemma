import Def.Matrix_Fin.MatrixFin_Fin.Matrix_Fin
import Initialize.Tactic.Attr.Basic
import Instance.GetElem.FunctionFin.Nat.Type.Fun_Lt
import Instance.GetElem.MatrixFin.Nat.Function.Fun_Lt
import Syntax.Term.Pow_Prod
import Syntax.Term.Stack
open scoped Matrix


/-- In each batch, stack the rows of the first matrix above those of the second. -/
@[path]
private lemma main
  {N n₀ n₁ m : ℕ}
-- given
  (X₀ : Fin N → α ^ (n₀ × m))
  (X₁ : Fin N → α ^ (n₁ × m)) :
-- imply
  ([k < N] ([i < n₀ + n₁]
    if h : (i : ℕ) < n₀ then X₀[k][i]'h
    else X₁[k][(i : ℕ) - n₀]'(by omega) : α ^ ((n₀ + n₁) × m))) =
    [k < N] Matrix.vstack X₀[k] X₁[k] := by
-- proof
  funext k
  ext i j
  change (if h : (i : ℕ) < n₀ then X₀[k][i]'h else X₁[k][(i : ℕ) - n₀]'(by omega)) j =
    Matrix.vstack X₀[k] X₁[k] i j
  by_cases h : (i : ℕ) < n₀ <;> simp [Matrix.vstack, h, GetElem.getElem]


-- created on 2026-10-07
-- updated on 2026-12-29
