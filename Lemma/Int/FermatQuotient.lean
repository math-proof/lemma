module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.FermatQuotient
open Int
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[fermatQuotient_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/FermatQuotient.lean)
-/
@[path]
private lemma main
  {p : ℕ}
  {a : ℤ}
-- given
  (hp : Nat.Prime p)
  (ha : IsCoprime a (p : ℤ)) :
-- imply
  fermatQuotient p hp a ha = (a ^ (p - 1) - 1) / (p : ℤ) :=
-- proof
  rfl


/--
[fermatQuotient_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/FermatQuotient.lean)
-/
public abbrev Int.fermatQuotient_eq := @_root_.main



/--
[natCast_mul_fermatQuotient](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/FermatQuotient.lean)
-/
@[path]
private lemma natCast_mul_fermatQuotient_path
  {p : ℕ}
  {a : ℤ}
-- given
  (hp : Nat.Prime p)
  (ha : IsCoprime a (p : ℤ)) :
-- imply
  (p : ℤ) * fermatQuotient p hp a ha = a ^ (p - 1) - 1 := by
-- proof
  unfold fermatQuotient
  exact Int.mul_ediv_cancel' (Int.prime_dvd_pow_sub_one hp ha)


-- created on 2026-10-20
-- updated on 2026-12-30