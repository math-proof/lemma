import Instance.Data.Vector.Vector
import Notation.Data.Vector.Cons


@[path]
private lemma main
-- given
  (head : List.Vector α n)
  (tail : List.Vector (List.Vector α n) m) :
-- imply
  ((head ::ᵥ tail).toList.map List.Vector.toList).flatten = head.toList ++ (tail.toList.map List.Vector.toList).flatten := by
-- proof
  grind [List.Vector.toList_cons]

@[path]
private lemma Fun
-- given
  (head : Fin n → α)
  (tail : Fin m → Fin n → α) :
-- imply
  ((List.ofFn (head ::ᵥ tail)).map List.ofFn).flatten =
    List.ofFn head ++ ((List.ofFn tail).map List.ofFn).flatten := by
-- proof
  change ((List.ofFn (Fin.cons head tail)).map List.ofFn).flatten =
    List.ofFn head ++ ((List.ofFn tail).map List.ofFn).flatten
  rw [List.ofFn_cons, List.map_cons, List.flatten_cons]


-- created on 2025-05-08
-- updated on 2026-11-29
