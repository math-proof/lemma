module
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.Recurrences.LucasSequenceFirstKind
open MetaMathlibExt


/--
[IsLucasSequenceFirstKind.initialZero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Recurrences/LucasSequenceFirstKind.lean)
-/
@[path]
private lemma initialZero
  {P Q : ℤ}
  {u : ℕ → ℤ}
-- given
  (h : IsLucasSequenceFirstKind P Q u) :
-- imply
  u 0 = 0 :=
-- proof
  h.1

/--
[IsLucasSequenceFirstKind.initialOne](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Recurrences/LucasSequenceFirstKind.lean)
-/
@[path]
private lemma initialOne
  {P Q : ℤ}
  {u : ℕ → ℤ}
-- given
  (h : IsLucasSequenceFirstKind P Q u) :
-- imply
  u 1 = 1 :=
-- proof
  h.2.1

/--
[IsLucasSequenceFirstKind.recurrenceStep](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Recurrences/LucasSequenceFirstKind.lean)
-/
@[path]
private lemma main
  {P Q : ℤ}
  {u : ℕ → ℤ}
  {n : ℕ}
-- given
  (h : IsLucasSequenceFirstKind P Q u) :
-- imply
  u (n + 2) = P * u (n + 1) - Q * u n :=
-- proof
  h.2.2 n


-- created on 2026-10-20
-- updated on 2026-12-10
