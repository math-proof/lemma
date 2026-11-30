module
public import Def.Data.Vector.Basic
public import Initialize.Tactic.Attr.Basic
public import Lemma.Vector.Get.of.Eq
public import Mathlib.Data.Vector.Basic
open Vector
public section


@[path]
private lemma main
  {x y : α}
-- given
  (hn : n > 0)
  (h : x ≠ y) :
-- imply
  List.Vector.replicate n x ≠ List.Vector.replicate n y := by
-- proof
  intro h_eq
  apply h
  have h_head := congrArg (fun v : List.Vector α n => v.get ⟨0, hn⟩) h_eq
  simpa [List.Vector.get_replicate] using h_head

@[path]
private lemma Fun
  {x y : α}
-- given
  (hn : n > 0)
  (h : x ≠ y) :
-- imply
  Function.replicate n x ≠ Function.replicate n y := by
-- proof
  intro h_eq
  exact h (congrFun h_eq ⟨0, hn⟩)


-- created on 2025-09-23
-- updated on 2026-11-30
