module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
public import Lemma.Vector.EqRothFlip.RothBox.Ne
open MathlibExt.NumberTheory.RothAuxiliary Fin Vector
public section


@[path]
private lemma main
  {m : ℕ}
  {r : Fin m → ℕ}
  {h k : Fin m}
-- given
  (hhk : k ≠ h)
  (j : RothBox r) :
-- imply
  rothCentered r (rothFlip r h j) k = rothCentered r j k := by
-- proof
  simp only [rothCentered, EqRothFlip.RothBox.Ne hhk]


-- created on 2026-10-21
-- updated on 2026-12-20
