module
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.Recurrences.PrimitiveDivisor
open scoped BigOperators
open LucasSequence


/--
[IsPrimitiveDivisor.pos](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Recurrences/PrimitiveDivisor.lean)
-/
@[path]
private lemma main
  {u : ℕ → ℤ}
  {d : ℤ}
  {n p : ℕ}
-- given
  (h : IsPrimitiveDivisor u d n p) :
-- imply
  n > 0 :=
-- proof
  h.1

/--
[IsPrimitiveDivisor.prime](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Recurrences/PrimitiveDivisor.lean)
-/
@[path]
private lemma prime
  {u : ℕ → ℤ}
  {d : ℤ}
  {n p : ℕ}
-- given
  (h : IsPrimitiveDivisor u d n p) :
-- imply
  p.Prime :=
-- proof
  h.2.1

/--
[IsPrimitiveDivisor.dvd_term](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Recurrences/PrimitiveDivisor.lean)
-/
@[path]
private lemma dvd_term
  {u : ℕ → ℤ}
  {d : ℤ}
  {n p : ℕ}
-- given
  (h : IsPrimitiveDivisor u d n p) :
-- imply
  (p : ℤ) ∣ u n :=
-- proof
  h.2.2.1

/--
[IsPrimitiveDivisor.not_dvd_badPart](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Recurrences/PrimitiveDivisor.lean)
-/
@[path]
private lemma not_dvd_badPart
  {u : ℕ → ℤ}
  {d : ℤ}
  {n p : ℕ}
-- given
  (h : IsPrimitiveDivisor u d n p) :
-- imply
  ¬(p : ℤ) ∣ d * ∏ k ∈ Finset.Ico 1 n, u k :=
-- proof
  h.2.2.2

/--
[IsPrimitiveDivisor.not_dvd_discriminant](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Recurrences/PrimitiveDivisor.lean)
-/
@[path]
private lemma not_dvd_discriminant
  {u : ℕ → ℤ}
  {d : ℤ}
  {n p : ℕ}
-- given
  (h : IsPrimitiveDivisor u d n p) :
-- imply
  ¬(p : ℤ) ∣ d := by
-- proof
  intro hp
  exact not_dvd_badPart h (dvd_mul_of_dvd_left hp _)

/--
[IsPrimitiveDivisor.not_dvd_prior](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Recurrences/PrimitiveDivisor.lean)
-/
@[path]
private lemma not_dvd_prior
  {u : ℕ → ℤ}
  {d : ℤ}
  {n p k : ℕ}
-- given
  (h : IsPrimitiveDivisor u d n p)
  (hk : k ∈ Finset.Ico 1 n) :
-- imply
  ¬(p : ℤ) ∣ u k := by
-- proof
  intro hp
  apply not_dvd_badPart h
  exact dvd_mul_of_dvd_right (dvd_trans hp (Finset.dvd_prod_of_mem u hk)) _


-- created on 2026-10-20
-- updated on 2026-12-13
