import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Int.LtToNat.is.Lt.Ge_0)
- [comm](?lemma=Int.LtToNat.is.Lt.Ge_0)
- [mp](?lemma=Int.LtToNat.is.Lt.Ge_0)
- [mpr](?lemma=Int.LtToNat.is.Lt.Ge_0)
-/
@[path, comm, mp, mpr]
private lemma main
  {z : ℤ}
-- given
  (h : z ≥ 0)
  (n : ℕ) :
-- imply
  z.toNat < n ↔ z < n :=
-- proof
  Int.toNat_lt h


-- created on 2025-08-02
-- updated on 2026-12-30
