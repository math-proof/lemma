import Lemma.Tensor.All_Gt.of.Gt.Stack
import Lemma.Tensor.GtStack.of.All_Gt
open Tensor


@[path]
private lemma main
  [Preorder α]
  {f g : Fin n → Tensor α s} :
-- imply
  (∀ i : Fin n, f[i] > g[i]) ↔ [i < n] f[i] > [i < n] g[i] :=
-- proof
  ⟨GtStack.of.All_Gt, All_Gt.of.Gt.Stack⟩

@[path]
private lemma ndarray
  [Preorder α]
  {f g : Fin n → NDArray α s} :
-- imply
  (∀ i : Fin n, f[i] > g[i]) ↔ [i : n] f[i] > [i : n] g[i] :=
-- proof
  ⟨GtStack.of.All_Gt.ndarray, All_Gt.of.Gt.Stack.ndarray⟩


-- created on 2022-03-31
-- updated on 2026-12-20
