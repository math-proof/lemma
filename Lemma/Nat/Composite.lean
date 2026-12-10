module
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.Composite


/--
[IsComposite.one_lt](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Composite.lean)
-/
@[path]
private lemma one_lt
  {n : ℕ}
-- given
  (h : n.IsComposite) :
-- imply
  n > 1 :=
-- proof
  h.1

/--
[IsComposite.not_prime](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Composite.lean)
-/
@[path]
private lemma main
  {n : ℕ}
-- given
  (h : n.IsComposite) :
-- imply
  ¬ n.Prime :=
-- proof
  h.2


-- created on 2026-10-20
-- updated on 2026-12-10
