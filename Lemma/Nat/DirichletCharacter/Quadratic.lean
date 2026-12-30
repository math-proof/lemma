module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.DirichletCharacter.Quadratic
open MetaMathlibExt
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[kroneckerSym_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/DirichletCharacter/Quadratic.lean)
-/
@[path]
private lemma main
  (D : ℤ) :
-- imply
  kroneckerSym D 0 = if D.natAbs = 1 then 1 else 0 := by
-- proof
  simp [kroneckerSym]


/--
[kroneckerSym_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/DirichletCharacter/Quadratic.lean)
-/
public abbrev MetaMathlibExt.kroneckerSym_zero := @_root_.main



/--
[kroneckerSym_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/DirichletCharacter/Quadratic.lean)
-/
@[path]
private lemma kroneckerSym_one_path
  (D : ℤ) :
-- imply
  kroneckerSym D 1 = 1 := by
-- proof
  simp [kroneckerSym]


/--
[kroneckerSym_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/DirichletCharacter/Quadratic.lean)
-/
public abbrev MetaMathlibExt.kroneckerSym_one := @_root_.kroneckerSym_one_path



/--
[kroneckerAtPrime_two](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/DirichletCharacter/Quadratic.lean)
-/
@[path]
private lemma kroneckerAtPrime_two_path
  {D : ℤ} :
-- imply
  kroneckerAtPrime D 2 = kroneckerAtTwo D := by
-- proof
  simp [kroneckerAtPrime]


/--
[kroneckerAtPrime_two](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/DirichletCharacter/Quadratic.lean)
-/
public abbrev MetaMathlibExt.kroneckerAtPrime_two := @_root_.kroneckerAtPrime_two_path



/--
[kroneckerSym_two](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/DirichletCharacter/Quadratic.lean)
-/
@[path]
private lemma kroneckerSym_two_path
  (D : ℤ) :
-- imply
  kroneckerSym D 2 = kroneckerAtTwo D := by
-- proof
  have hprime : Nat.Prime 2 := Nat.prime_two
  have hlist : Nat.primeFactorsList 2 = [2] :=
    Nat.primeFactorsList_prime hprime
  rw [kroneckerSym, ite_eq_right (by decide), hlist]
  simp [kroneckerAtPrime]


/--
[kroneckerSym_two](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/DirichletCharacter/Quadratic.lean)
-/
public abbrev MetaMathlibExt.kroneckerSym_two := @_root_.kroneckerSym_two_path



/--
[kroneckerSym_prime](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/DirichletCharacter/Quadratic.lean)
-/
@[path]
private lemma kroneckerSym_prime_path
  (D : ℤ)
  (p : ℕ)
-- given
  (hp : p.Prime) :
-- imply
  kroneckerSym D p = kroneckerAtPrime D p := by
-- proof
  have hne : p ≠ 0 := hp.ne_zero
  have hlist : p.primeFactorsList = [p] := Nat.primeFactorsList_prime hp
  rw [kroneckerSym, ite_eq_right hne, hlist]
  simp


-- created on 2026-10-20
-- updated on 2026-12-30