import Def.Data.Vector.Basic
import Instance.Data.Vector.Vector


@[path]
private lemma main
-- given
  (n : ℕ)
  (x : α ) :
-- imply
  List.Vector.replicate n x = (List.Vector.range n).map fun _ => x := by
-- proof
  ext i
  simp

@[path, Fun]
private lemma Fun
-- given
  (n : ℕ)
  (x : α ) :
-- imply
  Function.replicate n x = (Function.range n).map fun _ => x := by
-- proof
  ext i
  simp [Function.map, Function.replicate]


-- created on 2025-11-30
-- updated on 2026-11-29
