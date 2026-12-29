import Lean
import Theorem.LinearAlgebra.Matrix.OfFun
import Syntax.Term.Stack
import Def.Matrix.Unexpander
import Syntax.Term.Pow_Prod
import Instance.GetElem.Matrix.Type.Function.Fun_True
import Lemma.Nat.Delta.eq.Ite
open Nat
open scoped Matrix


@[path]
private lemma main
  [AddMonoidWithOne α]
  {n : ℕ}
-- given
  (i : Fin n) :
-- imply
  (1 : α ^ (n × n))[i] = [j < n] (Bool.toNat ((j : ℕ) = (i : ℕ)) : α) := by
-- proof
  funext j
  rw [Delta.eq.Ite]
  simp [GetElem.getElem, Matrix.one_apply]
  split_ifs <;> simp_all [Fin.ext_iff]


-- created on 2026-12-18
