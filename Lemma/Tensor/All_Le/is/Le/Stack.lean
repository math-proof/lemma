import Lemma.Tensor.All_Le.of.Le.Stack
import Lemma.Tensor.LeStack.of.All_Le
open Tensor


@[path]
private lemma main
  [LE α]
  {f g : Fin n → Tensor α s} :
-- imply
  (∀ i : Fin n, f[i] ≤ g[i]) ↔ [i < n] f[i] ≤ [i < n] g[i] :=
-- proof
  ⟨LeStack.of.All_Le, All_Le.of.Le.Stack⟩

@[path]
private lemma ndarray
  [LE α]
  {f g : Fin n → NDArray α s} :
-- imply
  (∀ i : Fin n, f[i] ≤ g[i]) ↔ [i : n] f[i] ≤ [i : n] g[i] :=
-- proof
  ⟨LeStack.of.All_Le.ndarray, All_Le.of.Le.Stack.ndarray⟩


-- created on 2022-03-31
-- updated on 2026-12-20
