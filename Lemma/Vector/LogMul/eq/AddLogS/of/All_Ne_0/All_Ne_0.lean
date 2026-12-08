import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.TypeStar
import Theorem.GetElem.EqGet.Lt.Nat.FunctionFin
import Theorem.GetElem.EqGet.Fin.FunctionFin
import Instance.Data.Fin.Logarithm
import Lemma.Real.LogMul.eq.AddLogS.of.Ne_0.Ne_0
import Instance.Data.Vector.Functions
open Real Vector Log


@[path]
private lemma main
  [LogPos α]
  {x y : List.Vector α n}
-- given
  (h₀ : ∀ i : Fin n, x[i] ≠ 0)
  (h₁ : ∀ i : Fin n, y[i] ≠ 0) :
-- imply
  log (x * y) = log x + log y := by
-- proof
  ext i
  rw [GetAdd.eq.AddGetS.fin]
  simp [Log.log]
  rw [GetMul.eq.MulGetS.fin]
  apply LogMul.eq.AddLogS.of.Ne_0.Ne_0 (h₀ i) (h₁ i)

@[path, Fun]
private lemma Fun
  [LogPos α]
  {x y : Fin n → α}
-- given
  (h₀ : ∀ i : Fin n, x[i] ≠ 0)
  (h₁ : ∀ i : Fin n, y[i] ≠ 0) :
-- imply
  log (x * y) = log x + log y := by
-- proof
  ext i
  simp [Log.log]
  apply LogMul.eq.AddLogS.of.Ne_0.Ne_0 (h₀ i) (h₁ i)


-- created on 2025-12-03
-- updated on 2026-11-29
