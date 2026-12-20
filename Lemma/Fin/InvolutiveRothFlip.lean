module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
public import Lemma.Fin.GetRothFlip.eq.Sub.of.RothBox
public import Lemma.Vector.EqRothFlip.RothBox.Ne
open MathlibExt.NumberTheory.RothAuxiliary Fin Vector
public section


@[path]
private lemma main
  {m : ℕ}
-- given
  (r : Fin m → ℕ)
  (h : Fin m) :
-- imply
  Function.Involutive (rothFlip r h) := by
-- proof
  intro j
  funext k
  if hkh : k = h then
    subst k
    apply Fin.ext
    rw [GetRothFlip.eq.Sub.of.RothBox, GetRothFlip.eq.Sub.of.RothBox]
    have hjle : (j h : ℕ) ≤ r h := Nat.le_of_lt_succ (j h).isLt
    omega
  else
    rw [EqRothFlip.RothBox.Ne hkh, EqRothFlip.RothBox.Ne hkh]


-- created on 2026-10-21
-- updated on 2026-12-20
