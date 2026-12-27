import Syntax.Logic.Quantifier.ExistsInWhere
import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Bool.All.is.All.AllNot)
- [mp](?lemma=Bool.All.AllNot.of.All)
- [mpr](?lemma=Bool.All.of.All.AllNot)
-/
@[path, mp, mpr]
private lemma main
-- given
  (f p : α → Prop) :
-- imply
  (∀ e, f e) ↔ (∀ e | p e, f e) ∧ (∀ e | ¬p e, f e) := by
-- proof
  grind


-- created on 2025-08-04
