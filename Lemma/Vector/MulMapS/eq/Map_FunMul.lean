import Lemma.Vector.EqGetRange
open Vector Nat


@[path]
private lemma main
  [Mul α]
-- given
  (f g : Fin n → α) :
-- imply
  (List.Vector.range n).map f * (List.Vector.range n).map g = (List.Vector.range n).map (fun i => f[i] * g[i]) := by
-- proof
  ext i
  simp [HMul.hMul]
  simp [Mul.mul]
  rw [EqGetRange.fin]
  simp [HMul.hMul]

@[path]
private lemma Fun
  [Mul α]
-- given
  (f g : Fin n → α) :
-- imply
  (Function.range n).map f * (Function.range n).map g = (Function.range n).map (fun i => f[i] * g[i]) :=
-- proof
  rfl


-- created on 2025-07-03
-- updated on 2026-11-30
