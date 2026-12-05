import Lemma.Vector.EqCons_Tail
open Vector


@[path]
private lemma main
  {s : List.Vector α (.succ n)}
  {f : α → β} :
-- imply
  s.map f = f s.head ::ᵥ s.tail.map f := by
-- proof
  rw [← EqCons_Tail s]
  apply List.Vector.map_cons

@[path]
private lemma Fun
  {s : Fin (.succ n) → α}
  {f : α → β} :
-- imply
  s.map f = f s.head ::ᵥ s.tail.map f := by
-- proof
  rw [← EqCons_Tail.fun_head s]
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [Function.cons, Function.map, Function.head]
  · simp [Function.cons, Function.map, Function.tail]


-- created on 2024-07-01
-- updated on 2026-12-05
