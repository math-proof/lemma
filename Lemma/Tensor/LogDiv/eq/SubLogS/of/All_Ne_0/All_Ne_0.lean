import Lemma.Tensor.DataSub.eq.SubDataS
import Lemma.Vector.LogDiv.eq.SubLogS.of.All_Ne_0.All_Ne_0
import Instance.Data.Tensor.Log
open Log Tensor Vector


@[path]
private lemma main
  [LogPos α]
  {X Y : Tensor α s}
-- given
  (h₀ : ∀ i : Fin s.prod, X.data[i] ≠ 0)
  (h₁ : ∀ i : Fin s.prod, Y.data[i] ≠ 0) :
-- imply
  log (X / Y) = log X - log Y := by
-- proof
  apply Eq.of.EqDataS
  rw [DataSub.eq.SubDataS]
  simp [Log.log]
  rw [DataDiv.eq.DivDataS]
  exact LogDiv.eq.SubLogS.of.All_Ne_0.All_Ne_0 h₀ h₁

@[path]
private lemma ndarray
  [LogPos α]
  {X Y : NDArray α s}
-- given
  (h₀ : ∀ i : Fin s.prod, X.data i ≠ 0)
  (h₁ : ∀ i : Fin s.prod, Y.data i ≠ 0) :
-- imply
  log (X / Y) = log X - log Y := by
-- proof
  apply congrArg NDArray.mk
  simp [Log.log]
  rw [DataDiv.eq.DivDataS.ndarray]
  funext i
  exact LogPos.log_div (h₀ i) (h₁ i)


-- created on 2025-12-04
-- updated on 2026-12-13
