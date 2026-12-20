module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
public import Lemma.Vector.EqRothBoxIndex.RothBox
open MathlibExt.NumberTheory.RothAuxiliary Fin Vector
public section


@[path]
private lemma main
  {m : ℕ} {r : Fin m → ℕ} :
-- imply
  Function.Injective (rothBoxIndex : RothBox r → RothMvIndex m) := by
-- proof
  intro i j hij
  funext h
  apply Fin.ext
  simpa only [EqRothBoxIndex.RothBox] using
    congrArg (fun k : RothMvIndex m ↦ k h) hij


-- created on 2026-10-21
-- updated on 2026-12-20
