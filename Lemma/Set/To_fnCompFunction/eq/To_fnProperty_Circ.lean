module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Abbrev.Analysis.Section_3_3.Part2
public import Lemma.Set.Eq
public section


/--
[Function.comp_eq_comp](https://github.com/teorth/analysis/blob/main/Analysis/Section_3_3.lean)
-/
@[path]
private lemma main
  [Chapter3.SetTheory]
  {X Y Z : Chapter3.Set}
  {g : Chapter3.Function Y Z}
  {f : Chapter3.Function X Y} :
-- imply
  (Chapter3.Function.comp g f).to_fn = g.to_fn ∘ f.to_fn := by
-- proof
  ext
  simp only [Set.Eq, Function.comp_apply]


-- created on 2026-10-22
-- updated on 2026-11-29
