import Syntax.Logic.Quantifier.Part4
import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Bool.All.is.All.AllNot)
- [mp](?lemma=Bool.All.is.All.AllNot)
- [mpr](?lemma=Bool.All.is.All.AllNot)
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
