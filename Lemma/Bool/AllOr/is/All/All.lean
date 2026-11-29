import Syntax.Logic.Quantifier.Part4
import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Bool.AllOr.is.All.All)
- [comm](?lemma=Bool.AllOr.is.All.All)
- [mp](?lemma=Bool.AllOr.is.All.All)
- [mpr](?lemma=Bool.AllOr.is.All.All)
-/
@[path, comm, mp, mpr]
private lemma main
-- given
  (f p q : α → Prop) :
-- imply
  (∀ e | p e ∨ q e, f e) ↔ (∀ e | p e, f e) ∧ ∀ e | q e, f e := by
-- proof
  aesop


-- created on 2025-08-04
