import Syntax.Logic.Quantifier.ExistsInWhere
import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Bool.AllOr.is.All.All)
- [comm](?lemma=Bool.All.All.is.AllOr)
- [mp](?lemma=Bool.All.All.All)
- [mpr](?lemma=Bool.AllOr.of.All.All)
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
-- updated on 2026-12-13
