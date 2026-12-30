module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.LucasPolytopicNumber.Part2
open scoped BigOperators
open MetaMathlibExt
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[lucasnomial_eq_zero_of_lt](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/LucasPolytopicNumber.lean)
-/
@[path]
private lemma main
  {P : LucasParameters}
  {n k : ℕ}
-- given
  (h : n < k) :
-- imply
  lucasnomial P n k = 0 := by
-- proof
  simp [lucasnomial, Nat.not_le.mpr h]


/--
[lucasnomial_eq_zero_of_lt](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/LucasPolytopicNumber.lean)
-/
public abbrev MetaMathlibExt.lucasnomial_eq_zero_of_lt := @_root_.main


/--
[lucasBracket_ne_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/LucasPolytopicNumber.lean)
-/
@[path]
private lemma lucasBracket_ne_zero_path
  (P : LucasParameters)
  {n : ℕ}
-- given
  (hn : n ≠ 0) :
-- imply
  lucasBracket P n ≠ 0 :=
-- proof
  P.bracket_ne_zero n hn


/--
[lucasBracket_ne_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/LucasPolytopicNumber.lean)
-/
public abbrev lucasBracket_ne_zero := @_root_.lucasBracket_ne_zero_path


/--
[lucasFactorial_ne_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/LucasPolytopicNumber.lean)
-/
@[path]
private lemma lucasFactorial_ne_zero_path
  {P : LucasParameters}
  {n : ℕ} :
-- imply
  lucasFactorial P n ≠ 0 := by
-- proof
  apply Finset.prod_ne_zero_iff.mpr
  intro k _
  exact lucasBracket_ne_zero_path P (Nat.succ_ne_zero k)


-- created on 2026-10-20
-- updated on 2026-12-30