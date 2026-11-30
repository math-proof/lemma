import Def.Data.Vector.Basic
import Instance.Data.Vector.Vector


@[path]
private lemma main
-- given
  (v : List.Vector α m)
  (i n : ℕ) :
-- imply
  (v.array_slice i n).val = v.val.array_slice i n := by
-- proof
  simp [List.Vector.array_slice]
  simp [List.array_slice]
  simp [List.Vector.drop]
  simp [List.Vector.take]
  cases v
  simp

@[path]
private lemma Fun
-- given
  (v : Fin m → α)
  (i n : ℕ) :
-- imply
  Function.val (Function.array_slice v i n) = List.array_slice v.val i n := by
-- proof
  unfold Function.val Function.array_slice List.array_slice
  simp only [Function.comp_def]
  apply List.ext_getElem
  · simp [List.length_take, List.length_drop]
  ·
    intro j hj hl
    rw [List.getElem_ofFn, List.getElem_take, List.getElem_drop, List.getElem_ofFn]


-- created on 2025-05-18
-- updated on 2026-11-30
