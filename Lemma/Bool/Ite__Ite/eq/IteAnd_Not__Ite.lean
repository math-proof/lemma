import Def.Tactic.Logic.Part4
import Lemma.Bool.BFn_Ite__Ite.is.And.ou.OrAndS
import Lemma.Bool.And_NotAnd_Not.is.OrAndS
import Lemma.Bool.And_And.is.And
import Lemma.Bool.IffOrAndS
import Lemma.Bool.OrOr
import Lemma.Bool.OrOr.is.Or_Or
import Lemma.Bool.NotOr.is.Imp.Not
open Bool Nat


@[path]
private lemma main
  [Decidable p]
  [Decidable q]
-- given
  (a b c : α) :
-- imply
  (if p then
    a
  else if q then
    b
  else
    c) = if q ∧ ¬p then
    b
  else if p then
    a
  else
    c := by
-- proof
  denote h_Q : Q = right
  have := And.ou.OrAndS.of.BFn_Ite__Ite h_Q
  rw [And_NotAnd_Not.is.OrAndS] at this
  simp at this
  rw [And_And.is.And (by simp : p → p) q] at this
  rw [IffOrAndS] at this
  rw [Or_Or.is.OrOr] at this
  rw [OrOr.comm] at this
  rw [OrOr.is.Or_Or] at this
  rw [← NotOr.is.Imp.Not] at this
  rw [← h_Q]
  apply Eq.symm
  rwa [BFn_Ite__Ite.is.And.ou.OrAndS (R := Eq)]


-- created on 2018-01-17
-- updated on 2026-12-13
