import Lemma.Tensor.All_Ge.of.Ge.Stack
import Lemma.Tensor.GeStack.of.All_Ge
open Tensor


@[path]
private lemma main
  [LE α]
  {f g : Fin n → Tensor α s} :
-- imply
  (∀ i : Fin n, f[i] ≥ g[i]) ↔ [i < n] f[i] ≥ [i < n] g[i] :=
-- proof
  ⟨GeStack.of.All_Ge, All_Ge.of.Ge.Stack⟩

@[path]
private lemma ndarray
  [LE α]
  {f g : Fin n → NDArray α s} :
-- imply
  (∀ i : Fin n, f[i] ≥ g[i]) ↔ [i : n] f[i] ≥ [i : n] g[i] :=
-- proof
  ⟨GeStack.of.All_Ge.ndarray, All_Ge.of.Ge.Stack.ndarray⟩


-- created on 2022-03-31
-- updated on 2026-12-20
