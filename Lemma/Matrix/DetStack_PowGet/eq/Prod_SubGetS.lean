import Mathlib.LinearAlgebra.Vandermonde
import Initialize.Tactic.Attr.Basic
import Instance.GetElem.FunctionFin.Nat.Type.Fun_Lt
import Mathlib.Data.Nat.Notation
import Instance.HPow.Type.Function.Function
import Instance.HPow.Type.Fin.Type
import Lean
import Theorem.LinearAlgebra.Matrix.OfFun
import Syntax.Term.Stack
import Def.Matrix.Unexpander
open scoped Matrix


@[path]
private lemma main
  {n : ℕ}
  {v : Fin n → ℝ} :
-- imply
  ([i < n] v[i] ^ (id : Fin n → Fin n)).det = ∏ j : Fin n, ∏ i < j, (v[j] - v[i]) := by
-- proof
  refine (Matrix.det_vandermonde v).trans ?_
  apply Finset.prod_comm' (by simp)


-- created on 2022-07-11
-- updated on 2026-12-27
