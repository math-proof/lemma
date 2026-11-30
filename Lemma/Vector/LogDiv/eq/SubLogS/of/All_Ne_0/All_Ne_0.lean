import Instance.Data.Fin.Logarithm
import Lemma.Real.LogDiv.eq.SubLogS.of.Ne_0.Ne_0
import Lemma.Vector.GetSub.eq.SubGetS
import Instance.Data.Vector.Functions
open Vector Real Log


@[path]
private lemma main
  [LogPos α]
  {x y : List.Vector α n}
-- given
  (h₀ : ∀ i : Fin n, x[i] ≠ 0)
  (h₁ : ∀ i : Fin n, y[i] ≠ 0) :
-- imply
  Log.log (x / y) = Log.log x - Log.log y := by
-- proof
  ext i
  rw [GetSub.eq.SubGetS.fin]
  simp [Log.log]
  rw [GetDiv.eq.DivGetS.fin]
  apply LogDiv.eq.SubLogS.of.Ne_0.Ne_0
  ·
    apply h₀
  ·
    apply h₁

@[path]
private lemma Fun
  [LogPos α]
  {x y : Fin n → α}
-- given
  (h₀ : ∀ i : Fin n, x[i] ≠ 0)
  (h₁ : ∀ i : Fin n, y[i] ≠ 0) :
-- imply
  Log.log (x / y) = Log.log x - Log.log y := by
-- proof
  funext i
  simp only [Log.log, Pi.div_apply, Pi.sub_apply]
  apply LogDiv.eq.SubLogS.of.Ne_0.Ne_0
  · exact h₀ i
  · exact h₁ i


-- created on 2025-12-03
-- updated on 2026-11-30
