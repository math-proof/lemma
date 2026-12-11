import Instance.HPow.FunctionFin.FunctionFin.FunctionFin
import Lemma.Vector.EqGetRange
open Vector


@[path]
private lemma main
  [HPow α β α]
-- given
  (f : Fin n → α)
  (g : Fin n → β) :
-- imply
  (List.Vector.range n).map f ^ (List.Vector.range n).map g = (List.Vector.range n).map (fun i => f[i] ^ g[i]) := by
-- proof
  ext i
  simp [HPow.hPow, EqGetRange.fin]

@[path]
private lemma Fun
  [HPow α β α]
-- given
  (f : Fin n → α)
  (g : Fin n → β) :
-- imply
  (Function.range n).map f ^ (Function.range n).map g = (Function.range n).map (fun i => f[i] ^ g[i]) :=
-- proof
  rfl


-- created on 2026-08-23
-- updated on 2026-11-30
