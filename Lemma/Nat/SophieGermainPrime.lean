module
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.SophieGermainPrime
open Nat


/--
[isSophieGermainPrime_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SophieGermainPrime.lean)
-/
@[path]
private lemma main
  {p : ℕ} :
-- imply
  IsSophieGermainPrime p ↔ Nat.Prime p ∧ Nat.Prime (2 * p + 1) :=
-- proof
  Iff.rfl

/--
[IsSophieGermainPrime.prime](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SophieGermainPrime.lean)
-/
@[path]
private lemma prime
  {p : ℕ}
-- given
  (h : IsSophieGermainPrime p) :
-- imply
  Nat.Prime p :=
-- proof
  h.1

/--
[IsSophieGermainPrime.prime_two_mul_add_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SophieGermainPrime.lean)
-/
@[path]
private lemma prime_two_mul_add_one
  {p : ℕ}
-- given
  (h : IsSophieGermainPrime p) :
-- imply
  Nat.Prime (2 * p + 1) :=
-- proof
  h.2


-- created on 2026-10-20
-- updated on 2026-12-10
