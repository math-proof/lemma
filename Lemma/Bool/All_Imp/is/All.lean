import Syntax.Logic.Quantifier.Part4
import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Bool.All_Imp.is.All)
- [comm](?lemma=Bool.All_Imp.is.All)
- [mp](?lemma=Bool.All_Imp.is.All)
- [mpr](?lemma=Bool.All_Imp.is.All)
-/
@[path, comm, mp, mpr]
private lemma main
-- given
  (p q : α → Prop) :
-- imply
  (∀ x, p x → q x) ↔ ∀ x | p x, q x :=
-- proof
  Iff.rfl


-- created on 2018-09-18
-- updated on 2026-10-26
