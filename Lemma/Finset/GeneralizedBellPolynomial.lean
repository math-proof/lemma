module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.Combinatorics.GeneralizedBellPolynomial
open scoped BigOperators
open MetaMathlibExt
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[genStirling_zero_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/GeneralizedBellPolynomial.lean)
-/
@[path]
private lemma main
  [CommRing R]
  {s h : R} :
-- imply
  genStirling s h 0 0 = 1 :=
-- proof
  rfl


/--
[genStirling_zero_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/GeneralizedBellPolynomial.lean)
-/
public abbrev MetaMathlibExt.genStirling_zero_zero := @_root_.main


/--
[genStirling_zero_succ](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/GeneralizedBellPolynomial.lean)
-/
@[path]
private lemma genStirling_zero_succ_path
  [CommRing R]
  {s h : R}
  {k : ℕ} :
-- imply
  genStirling s h 0 (k + 1) = 0 :=
-- proof
  rfl


/--
[genStirling_zero_succ](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/GeneralizedBellPolynomial.lean)
-/
public abbrev MetaMathlibExt.genStirling_zero_succ := @_root_.genStirling_zero_succ_path


/--
[genStirling_succ_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/GeneralizedBellPolynomial.lean)
-/
@[path]
private lemma genStirling_succ_zero_path
  [CommRing R]
  {s h : R}
  {n : ℕ} :
-- imply
  genStirling s h (n + 1) 0 = 0 :=
-- proof
  rfl


/--
[genStirling_succ_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/GeneralizedBellPolynomial.lean)
-/
public abbrev MetaMathlibExt.genStirling_succ_zero := @_root_.genStirling_succ_zero_path


/--
[genStirling_succ_succ](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/GeneralizedBellPolynomial.lean)
-/
@[path]
private lemma genStirling_succ_succ_path
  [CommRing R]
  {s h : R}
  {n k : ℕ} :
-- imply
  genStirling s h (n + 1) (k + 1) = genStirling s h n k +
      h * ((↑(k + 1) : R) + s * (↑(n - (k + 1)) : R)) *
        genStirling s h n (k + 1) :=
-- proof
  rfl


/--
[genStirling_succ_succ](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/GeneralizedBellPolynomial.lean)
-/
public abbrev MetaMathlibExt.genStirling_succ_succ := @_root_.genStirling_succ_succ_path


/--
[genBellPolynomial_eval_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/GeneralizedBellPolynomial.lean)
-/
@[path]
private lemma genBellPolynomial_eval_one_path
  [CommRing R]
  {s h : R}
  {n : ℕ} :
-- imply
  genBellPolynomial s h n 1 = genBellNumber s h n := by
-- proof
  simp [genBellPolynomial, genBellNumber]


-- created on 2026-10-20
-- updated on 2026-12-30