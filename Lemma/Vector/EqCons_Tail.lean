import Lemma.Vector.Head.eq.Get_0
import Notation.Data.Vector.Cons
open Vector


/--
attribute generated:
- [path](?lemma=Vector.EqCons_Tail)
- [comm](?lemma=Vector.EqCons_Tail)
-/
@[path, comm]
private lemma main
-- given
  (s : List.Vector α (.succ n)) :
-- imply
  s[0] ::ᵥ s.tail = s := by
-- proof
  let ⟨s, _⟩ := s
  match s with
  | [] =>
    contradiction
  | head :: tail =>
    constructor

@[path, comm]
private lemma Fun
-- given
  (s : Fin (.succ n) → α) :
-- imply
  s[0] ::ᵥ s.tail = s := by
-- proof
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [Function.cons]
  · simp [Function.cons, Function.tail]


@[path, comm]
private lemma head
-- given
  (s : List.Vector α (.succ n)) :
-- imply
  s.head ::ᵥ s.tail = s := by
-- proof
  rw [Vector.Head.eq.Get_0]
  apply main

@[path, comm]
private lemma Fun_head
-- given
  (s : Fin (.succ n) → α) :
-- imply
  s.head ::ᵥ s.tail = s := by
-- proof
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [Function.head, Function.cons]
  · simp [Function.cons, Function.tail]


-- created on 2025-05-08
-- updated on 2026-11-29
