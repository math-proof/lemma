import Lemma.Vector.EqGetRange
open Vector Nat


@[path]
private lemma main
  [Add α]
-- given
  (f g : Fin n → α) :
-- imply
  (List.Vector.range n).map f + (List.Vector.range n).map g = (List.Vector.range n).map (fun i => f i + g i) := by
-- proof
  ext i
  simp [HAdd.hAdd]
  simp [Add.add]
  rw [EqGetRange.fin]
  simp [HAdd.hAdd]

@[path]
private lemma Fun
  [Add α]
-- given
  (f g : Fin n → α) :
-- imply
  (Function.range n).map f + (Function.range n).map g = (Function.range n).map (fun i => f[i] + g[i]) :=
-- proof
  rfl


-- created on 2025-07-20
-- updated on 2026-12-10
