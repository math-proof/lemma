import Syntax.Logic.Quantifier.ExistsInWhere
import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Bool.Any_And.is.AnyAnd)
- [comm](?lemma=Bool.AnyAnd.is.Any_And)
- [mp](?lemma=Bool.AnyAnd.of.Any_And)
- [mpr](?lemma=Bool.Any_And.of.AnyAnd)
-/
@[path, comm, mp, mpr]
private lemma main
-- given
  (f g p : α → Prop) :
-- imply
  (∃ x | f x, g x ∧ p x) ↔ ∃ x | f x ∧ g x, p x := by
-- proof
  aesop


@[path, comm, mp, mpr]
private lemma Comm
-- given
  (f g p : α → Prop) :
-- imply
  (∃ x | f x, p x ∧ g x) ↔ ∃ x | f x ∧ g x, p x := by
-- proof
  aesop


-- created on 2025-07-29
