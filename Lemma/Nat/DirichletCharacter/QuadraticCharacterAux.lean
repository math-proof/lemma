module
public import Initialize.Tactic.Attr.Basic
public import Theorem.Nat.DirichletCharacter.Quadratic
open MetaMathlibExt


public abbrev MetaMathlibExt.IsFundamentalDiscriminant.ne_zero
  (D : ℤ)
-- given
  (hD : IsFundamentalDiscriminant D) :
-- imply
  D ≠ 0 := by
-- proof
  rintro rfl
  cases hD with
  | inl hleft =>
    obtain ⟨_, hmod⟩ := hleft
    omega
  | inr hright =>
    obtain ⟨m, hm, hsqm, _⟩ := hright
    have hm0 : m = 0 := by omega
    have hdvd : (2 : ℤ) * 2 ∣ 0 := dvd_zero _
    have hsq0 : Squarefree (0 : ℤ) := by
      rwa [← hm0]
    have hunit : IsUnit (2 : ℤ) := hsq0 2 hdvd
    simp [Int.isUnit_iff] at hunit

public abbrev MetaMathlibExt.IsFundamentalDiscriminant.natAbs_pos
  {D : ℤ}
-- given
  (hD : IsFundamentalDiscriminant D) :
-- imply
  0 < D.natAbs := by
-- proof
  exact Int.natAbs_pos.mpr (hD.ne_zero D)

public abbrev MetaMathlibExt.eq_one_of_natAbs_one_of_ne_neg_one (D : ℤ)
  (hN : D.natAbs = 1) (hD : D ≠ -1) : D = 1 := by
  have h12 : D = 1 ∨ D = -1 := by omega
  cases h12 with
  | inl h => exact h
  | inr h => exact absurd h hD

public abbrev MetaMathlibExt.kroneckerSym_one_left
  (n : ℕ) :
-- imply
  kroneckerSym 1 n = 1 := by
-- proof
  if hn0 : n = 0 then
    subst hn0
    rw [kroneckerSym_zero]
    simp
  else
    simp only [kroneckerSym, hn0, ite_false]
    apply List.prod_eq_one
    intro x hx
    obtain ⟨p, hp_mem, hpx⟩ := List.mem_map.mp hx
    have hp_prime : p.Prime :=
      Nat.prime_of_mem_primeFactorsList hp_mem
    rw [← hpx]
    if hp2 : p = 2 then
      subst hp2
      rw [kroneckerAtPrime_two]
      decide
    else
      have : Fact p.Prime := ⟨hp_prime⟩
      simp [kroneckerAtPrime, hp2, hp_prime]

public abbrev MetaMathlibExt.kroneckerSym_mul
  (D : ℤ)
-- given
  (hD : D ≠ -1)
  (m n : ℕ) :
-- imply
  kroneckerSym D (m * n) =
    kroneckerSym D m * kroneckerSym D n := by
-- proof
  if hm : m = 0 then
    subst hm
    rw [zero_mul]
    have h0 : kroneckerSym D 0 =
        if D.natAbs = 1 then 1 else 0 :=
      kroneckerSym_zero D
    if hN : D.natAbs = 1 then
      have hD1 : D = 1 :=
        eq_one_of_natAbs_one_of_ne_neg_one D hN hD
      subst hD1
      rw [kroneckerSym_one_left 0,
        kroneckerSym_one_left n, mul_one]
    else
      rw [h0, ite_eq_right hN, zero_mul]
  else if hn : n = 0 then
    subst hn
    rw [mul_zero]
    have h0 : kroneckerSym D 0 =
        if D.natAbs = 1 then 1 else 0 :=
      kroneckerSym_zero D
    if hN : D.natAbs = 1 then
      have hD1 : D = 1 :=
        eq_one_of_natAbs_one_of_ne_neg_one D hN hD
      subst hD1
      rw [kroneckerSym_one_left m,
        kroneckerSym_one_left 0, mul_one]
    else
      rw [h0, ite_eq_right hN, mul_zero]
  else
    have hmn : m * n ≠ 0 := mul_ne_zero hm hn
    have hperm : (m * n).primeFactorsList.Perm
      (m.primeFactorsList ++ n.primeFactorsList) :=
      Nat.perm_primeFactorsList_mul hm hn
    simp only [kroneckerSym, hmn, ite_false, hm, hn]
    have hmap := hperm.map (kroneckerAtPrime D)
    have hperm_prod := hmap.prod_eq
    rwa [List.map_append, List.prod_append] at hperm_prod

public abbrev MetaMathlibExt.kroneckerSym_eq_jacobiSym_of_prime_ne_two
  (D : ℤ)
  (p : ℕ)
-- given
  (hp : p.Prime)
  (hp2 : p ≠ 2) :
-- imply
  kroneckerSym D p = jacobiSym D p := by
-- proof
  have : Fact p.Prime := ⟨hp⟩
  have hprime_eq : kroneckerSym D p = kroneckerAtPrime D p :=
    kroneckerSym_prime D p hp
  have h_at : kroneckerAtPrime D p = legendreSym p D := by
    simp [kroneckerAtPrime, hp2, hp]
  have hleg : legendreSym p D = jacobiSym D p :=
    jacobiSym.legendreSym.to_jacobiSym p D
  rw [hprime_eq, h_at, hleg]


/--
[IsFundamentalDiscriminant.ne_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/DirichletCharacter/QuadraticCharacterAux.lean)
-/
@[path]
private lemma main
  {D : ℤ}
-- given
  (h : IsFundamentalDiscriminant D) :
-- imply
  D ≠ 0 :=
-- proof
  _root_.MetaMathlibExt.IsFundamentalDiscriminant.ne_zero D h

/--
[IsFundamentalDiscriminant.natAbs_pos](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/DirichletCharacter/QuadraticCharacterAux.lean)
-/
@[path]
private lemma natAbs_pos_aux
  {D : ℤ}
-- given
  (h : IsFundamentalDiscriminant D) :
-- imply
  D.natAbs > 0 :=
-- proof
  _root_.MetaMathlibExt.IsFundamentalDiscriminant.natAbs_pos h

/--
[eq_one_of_natAbs_one_of_ne_neg_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/DirichletCharacter/QuadraticCharacterAux.lean)
-/
@[path]
private lemma eq_one_of_natAbs_one_of_ne_neg_one_aux
  {D : ℤ}
-- given
  (h : D.natAbs = 1)
  (h' : D ≠ -1) :
-- imply
  D = 1 :=
-- proof
  _root_.MetaMathlibExt.eq_one_of_natAbs_one_of_ne_neg_one D h h'

/--
[kroneckerSym_one_left](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/DirichletCharacter/QuadraticCharacterAux.lean)
-/
@[path]
private lemma kroneckerSym_one_left_aux
-- given
  (n : ℕ) :
-- imply
  kroneckerSym 1 n = 1 :=
-- proof
  _root_.MetaMathlibExt.kroneckerSym_one_left n

/--
[kroneckerSym_mul](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/DirichletCharacter/QuadraticCharacterAux.lean)
-/
@[path]
private lemma kroneckerSym_mul_aux
  {D : ℤ}
-- given
  (h : D ≠ -1)
  (m n : ℕ) :
-- imply
  kroneckerSym D (m * n) =
    kroneckerSym D m * kroneckerSym D n :=
-- proof
  _root_.MetaMathlibExt.kroneckerSym_mul D h m n

/--
[kroneckerSym_eq_jacobiSym_of_prime_ne_two](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/DirichletCharacter/QuadraticCharacterAux.lean)
-/
@[path]
private lemma kroneckerSym_eq_jacobiSym_of_prime_ne_two_aux
  {D : ℤ}
  {p : ℕ}
-- given
  (h : p.Prime)
  (h' : p ≠ 2) :
-- imply
  kroneckerSym D p = jacobiSym D p :=
-- proof
  _root_.MetaMathlibExt.kroneckerSym_eq_jacobiSym_of_prime_ne_two D p h h'


-- created on 2026-10-20
-- updated on 2026-12-15
