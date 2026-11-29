module
public import Initialize.Tactic.Attr.Basic
public section


/--
attribute generated:
- [path](?lemma=Nat.OfNat.eq.Cast)
- [comm](?lemma=Nat.OfNat.eq.Cast)
-/
@[path, comm]
private lemma main
  [Semiring α]
-- given
  (d : ℕ) :
-- imply
  OfNat.ofNat (α := α) d = Nat.cast d :=
-- proof
  Lean.Grind.Semiring.ofNat_eq_natCast d


-- created on 2025-06-17
-- updated on 2026-11-29
