module
public import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Int.EqCeil.is.Lt.et.Le)
- [comm](?lemma=Int.Lt.et.Le.is.EqCeil)
- [mp](?lemma=Int.Lt.et.Le.of.EqCeil)
- [mpr](?lemma=Int.EqCeil.of.Lt.et.Le)
-/
@[path, comm, mp, mpr]
private lemma main
  [Ring α] [LinearOrder α] [IsStrictOrderedRing α]
  [FloorRing α]
-- given
  (a : α)
  (z : ℤ) :
-- imply
  ⌈a⌉ = z ↔ ↑z - 1 < a ∧ a ≤ ↑z :=
-- proof
  Int.ceil_eq_iff

-- Preserve the names exported before the explicit conjunction marker.
public section
alias Int.EqCeil.is.Lt.Le := Int.EqCeil.is.Lt.et.Le
alias Int.Lt.Le.is.EqCeil := Int.Lt.et.Le.is.EqCeil
alias Int.Lt.Le.of.EqCeil := Int.Lt.et.Le.of.EqCeil
alias Int.EqCeil.of.Lt.Le := Int.EqCeil.of.Lt.et.Le
end


-- created on 2025-03-20
-- updated on 2026-12-30
