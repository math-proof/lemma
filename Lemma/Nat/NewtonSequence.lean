module
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.NewtonSequence
open MetaMathlibExt


/--
[IsNewtonSequence.eq_recurrence](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NewtonSequence.lean)
-/
@[path]
private lemma main
  [CommSemiring R]
  {a c : ℕ → R}
  {n : ℕ}
-- given
  (h : IsNewtonSequence a c) :
-- imply
  a (n + 1) =
      (∑ j < n, a (n - j) * c (j + 1)) + ((n + 1 : ℕ) : R) * c (n + 1) := by
-- proof
  simpa [Nat.Iio_eq_range] using h n


-- created on 2026-10-20
-- updated on 2026-12-10
