import Lemma.Tensor.LeStackS.of.All_Le
open Tensor


@[path]
private lemma main
  [LE α]
  {f g : Fin n → Tensor α s}
-- given
  (h : ∀ i : Fin n, f[i] ≥ g[i]) :
-- imply
  [i < n] f[i] ≥ [i < n] g[i] :=
-- proof
  LeStackS.of.All_Le h

@[path]
private lemma ndarray
  [LE α]
  {f g : Fin n → NDArray α s}
-- given
  (h : ∀ i : Fin n, f[i] ≥ g[i]) :
-- imply
  [i : n] f[i] ≥ [i : n] g[i] :=
-- proof
  LeStackS.of.All_Le.ndarray h


-- created on 2022-01-01
-- updated on 2026-12-15
