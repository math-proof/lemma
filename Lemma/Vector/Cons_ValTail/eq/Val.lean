import Lemma.Vector.EqCons_Tail
open Vector


/--
attribute generated:
- [path](?lemma=Vector.Cons_ValTail.eq.Val)
- [comm](?lemma=Vector.Val.eq.Cons_ValTail)
-/
@[path, comm]
private lemma main
-- given
  (s : List.Vector α (.succ n)) :
-- imply
  s[0] :: s.tail.val = s.val := by
-- proof
  simpa using congrArg Subtype.val (EqCons_Tail s)

@[path, comm]
private lemma head
-- given
  (s : List.Vector α (.succ n)) :
-- imply
  s.head :: s.tail.val = s.val := by
-- proof
  rw [Head.eq.Get_0]
  apply main

@[path, comm]
private lemma Fun
-- given
  (s : Fin (.succ n) → α) :
-- imply
  s[0] :: s.tail.val = s.val := by
-- proof
  have h := congrArg Function.val (EqCons_Tail.fun s)
  simp only [Function.val, Function.cons] at h
  rwa [List.ofFn_succ] at h

@[path, comm]
private lemma Fun_head
-- given
  (s : Fin (.succ n) → α) :
-- imply
  s.head :: s.tail.val = s.val := by
-- proof
  rw [Head.eq.Get_0.fun]
  apply Fun


-- created on 2026-07-15
-- updated on 2026-12-01
