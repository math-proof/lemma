module
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.SocialistPrime
open Nat


/--
[IsSocialistPrime.prime](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SocialistPrime.lean)
-/
@[path]
private lemma main
  {p : ℕ}
-- given
  (h : IsSocialistPrime p) :
-- imply
  Nat.Prime p :=
-- proof
  h.1

/--
[IsSocialistPrime.five_lt](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SocialistPrime.lean)
-/
@[path]
private lemma five_lt
  {p : ℕ}
-- given
  (h : IsSocialistPrime p) :
-- imply
  5 < p :=
-- proof
  h.2.1

/--
[IsSocialistPrime.pairwise](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SocialistPrime.lean)
-/
@[path]
private lemma pairwise
  {p : ℕ}
-- given
  (h : IsSocialistPrime p) :
-- imply
  Set.Pairwise (Set.Icc 2 (p - 1)) (fun k l => k.factorial % p ≠ l.factorial % p) :=
-- proof
  h.2.2

/--
[IsSocialistPrime.factorial_mod_ne](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SocialistPrime.lean)
-/
@[path]
private lemma factorial_mod_ne
  {p a b : ℕ}
-- given
  (h : IsSocialistPrime p)
  (ha : a ∈ Set.Icc 2 (p - 1))
  (hb : b ∈ Set.Icc 2 (p - 1))
  (hab : a ≠ b) :
-- imply
  a.factorial % p ≠ b.factorial % p :=
-- proof
  pairwise h ha hb hab


-- created on 2026-10-20
-- updated on 2026-12-12
