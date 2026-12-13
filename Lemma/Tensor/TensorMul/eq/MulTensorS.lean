import Lemma.Tensor.DataMul.eq.MulDataS
import Lemma.Tensor.Eq.is.EqDataS
open Tensor


@[path]
private lemma main
  [Mul α]
  {s : List ℕ}
-- given
  (a b : List.Vector α s.prod) :
-- imply
  (⟨a * b⟩ : Tensor α s) = (⟨a⟩ : Tensor α s) * (⟨b⟩ : Tensor α s) := by
-- proof
  apply Eq.of.EqDataS
  simp [DataMul.eq.MulDataS]

@[path]
private lemma ndarray
  [Mul α]
  {s : List ℕ}
-- given
  (a b : Fin s.prod → α) :
-- imply
  (⟨a * b⟩ : NDArray α s) = (⟨a⟩ : NDArray α s) * (⟨b⟩ : NDArray α s) := by
-- proof
  rfl


-- created on 2025-12-03
-- updated on 2026-12-14
