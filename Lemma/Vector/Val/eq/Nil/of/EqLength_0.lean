import Def.Data.Vector.Basic
import Lemma.List.Eq_Nil.is.EqLength_0
open List


@[path]
private lemma main
  {a : List.Vector α n}
-- given
  (h : a.length = 0) :
-- imply
  a.val = [] := by
-- proof
  apply Eq_Nil.of.EqLength_0
  simp_all

@[path]
private lemma Fun
  {a : Fin n → α}
-- given
  (h : a.length = 0) :
-- imply
  a.val = [] := by
-- proof
  simp only [Function.length] at h
  subst h
  simp [Function.val]


-- created on 2025-05-29
-- updated on 2026-11-29
