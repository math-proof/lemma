module
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.FrobeniusPseudoprime
open Polynomial Nat


public abbrev Polynomial.IsGreatestCommonMonicDivisor.unfold
  [CommRing R]
  {h g₁ g₂ : _root_.Polynomial R} :
-- imply
  IsGreatestCommonMonicDivisor h g₁ g₂ ↔
    (h.Monic ∧ g₁.Monic ∧ g₂.Monic ∧
    Ideal.span ({g₁, g₂} : Set (_root_.Polynomial R)) =
    Ideal.span ({h} : Set (_root_.Polynomial R))) :=
-- proof
  Iff.rfl

/--
[IsGreatestCommonMonicDivisor.unfold](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/FrobeniusPseudoprime.lean)
-/
@[path]
private lemma main
  [CommRing R]
  {h g₁ g₂ : _root_.Polynomial R} :
-- imply
  IsGreatestCommonMonicDivisor h g₁ g₂ ↔
    (h.Monic ∧ g₁.Monic ∧ g₂.Monic ∧
    Ideal.span ({g₁, g₂} : Set (_root_.Polynomial R)) =
    Ideal.span ({h} : Set (_root_.Polynomial R))) :=
-- proof
  Polynomial.IsGreatestCommonMonicDivisor.unfold


public abbrev Nat.IsFrobeniusProbablePrime.unfold
  {n : ℕ}
  {f : _root_.Polynomial ℤ} :
-- imply
  IsFrobeniusProbablePrime n f ↔
    (f.Monic ∧ Odd n ∧ n > 1 ∧
    _root_.Nat.Coprime n (Int.natAbs (f.eval 0 * f.discr)) ∧
    ∃ F fs : ℕ → _root_.Polynomial (ZMod n),
    ∃ q : ℕ → ℕ,
    fs 0 = f.map (Int.castRingHom (ZMod n)) ∧
    fs f.natDegree = 1 ∧
    (∀ i ∈ Finset.Icc 1 f.natDegree,
    IsGreatestCommonMonicDivisor (F i)
    (Polynomial.X ^ n ^ i - Polynomial.X : _root_.Polynomial (ZMod n))
    (fs (i - 1)) ∧ fs (i - 1) = F i * fs i) ∧
    (∀ i ∈ Finset.Icc 2 f.natDegree,
    F i ∣ (F i).comp (Polynomial.X ^ n : _root_.Polynomial (ZMod n))) ∧
    (∀ i ∈ Finset.Icc 1 f.natDegree, Even i → (F i).natDegree = i * q i) ∧
    (-1 : ℤ) ^
    Finset.sum (Finset.Icc 1 f.natDegree)
    (fun i => if i % 2 = 0 then q i else 0) =
    jacobiSym f.discr n) :=
-- proof
  Iff.rfl

/--
[IsFrobeniusProbablePrime.unfold](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/FrobeniusPseudoprime.lean)
-/
@[path]
private lemma isFrobeniusProbablePrime_unfold_path
  {n : ℕ}
  {f : _root_.Polynomial ℤ} :
-- imply
  IsFrobeniusProbablePrime n f ↔
    (f.Monic ∧ Odd n ∧ n > 1 ∧
    _root_.Nat.Coprime n (Int.natAbs (f.eval 0 * f.discr)) ∧
    ∃ F fs : ℕ → _root_.Polynomial (ZMod n),
    ∃ q : ℕ → ℕ,
    fs 0 = f.map (Int.castRingHom (ZMod n)) ∧
    fs f.natDegree = 1 ∧
    (∀ i ∈ Finset.Icc 1 f.natDegree,
    IsGreatestCommonMonicDivisor (F i)
    (Polynomial.X ^ n ^ i - Polynomial.X : _root_.Polynomial (ZMod n))
    (fs (i - 1)) ∧ fs (i - 1) = F i * fs i) ∧
    (∀ i ∈ Finset.Icc 2 f.natDegree,
    F i ∣ (F i).comp (Polynomial.X ^ n : _root_.Polynomial (ZMod n))) ∧
    (∀ i ∈ Finset.Icc 1 f.natDegree, Even i → (F i).natDegree = i * q i) ∧
    (-1 : ℤ) ^
    Finset.sum (Finset.Icc 1 f.natDegree)
    (fun i => if i % 2 = 0 then q i else 0) =
    jacobiSym f.discr n) :=
-- proof
  Nat.IsFrobeniusProbablePrime.unfold


public abbrev Nat.IsFrobeniusProbablePrime.monic
  {n : ℕ}
  {f : _root_.Polynomial ℤ}
-- given
  (h : IsFrobeniusProbablePrime n f) :
-- imply
  f.Monic :=
-- proof
  h.1

/--
[IsFrobeniusProbablePrime.monic](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/FrobeniusPseudoprime.lean)
-/
@[path]
private lemma isFrobeniusProbablePrime_monic_path
  {n : ℕ}
  {f : _root_.Polynomial ℤ}
-- given
  (h : IsFrobeniusProbablePrime n f) :
-- imply
  f.Monic :=
-- proof
  Nat.IsFrobeniusProbablePrime.monic h


public abbrev Nat.IsFrobeniusProbablePrime.odd
  {n : ℕ}
  {f : _root_.Polynomial ℤ}
-- given
  (h : IsFrobeniusProbablePrime n f) :
-- imply
  Odd n :=
-- proof
  h.2.1

/--
[IsFrobeniusProbablePrime.odd](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/FrobeniusPseudoprime.lean)
-/
@[path]
private lemma isFrobeniusProbablePrime_odd_path
  {n : ℕ}
  {f : _root_.Polynomial ℤ}
-- given
  (h : IsFrobeniusProbablePrime n f) :
-- imply
  Odd n :=
-- proof
  Nat.IsFrobeniusProbablePrime.odd h


public abbrev Nat.IsFrobeniusProbablePrime.one_lt
  {n : ℕ}
  {f : _root_.Polynomial ℤ}
-- given
  (h : IsFrobeniusProbablePrime n f) :
-- imply
  n > 1 :=
-- proof
  h.2.2.1

/--
[IsFrobeniusProbablePrime.one_lt](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/FrobeniusPseudoprime.lean)
-/
@[path]
private lemma isFrobeniusProbablePrime_one_lt_path
  {n : ℕ}
  {f : _root_.Polynomial ℤ}
-- given
  (h : IsFrobeniusProbablePrime n f) :
-- imply
  n > 1 :=
-- proof
  Nat.IsFrobeniusProbablePrime.one_lt h


public abbrev Nat.IsFrobeniusPseudoprime.unfold
  {n : ℕ}
  {f : _root_.Polynomial ℤ} :
-- imply
  IsFrobeniusPseudoprime n f ↔
    (¬ n.Prime ∧ IsFrobeniusProbablePrime n f) :=
-- proof
  Iff.rfl

/--
[IsFrobeniusPseudoprime.unfold](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/FrobeniusPseudoprime.lean)
-/
@[path]
private lemma isFrobeniusPseudoprime_unfold_path
  {n : ℕ}
  {f : _root_.Polynomial ℤ} :
-- imply
  IsFrobeniusPseudoprime n f ↔
    (¬ n.Prime ∧ IsFrobeniusProbablePrime n f) :=
-- proof
  Nat.IsFrobeniusPseudoprime.unfold


public abbrev Nat.IsFrobeniusPseudoprime.composite
  {n : ℕ}
  {f : _root_.Polynomial ℤ}
-- given
  (h : IsFrobeniusPseudoprime n f) :
-- imply
  ¬ n.Prime :=
-- proof
  h.1

/--
[IsFrobeniusPseudoprime.composite](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/FrobeniusPseudoprime.lean)
-/
@[path]
private lemma isFrobeniusPseudoprime_composite_path
  {n : ℕ}
  {f : _root_.Polynomial ℤ}
-- given
  (h : IsFrobeniusPseudoprime n f) :
-- imply
  ¬ n.Prime :=
-- proof
  Nat.IsFrobeniusPseudoprime.composite h


public abbrev Nat.IsFrobeniusPseudoprime.probablePrime
  {n : ℕ}
  {f : _root_.Polynomial ℤ}
-- given
  (h : IsFrobeniusPseudoprime n f) :
-- imply
  IsFrobeniusProbablePrime n f :=
-- proof
  h.2

/--
[IsFrobeniusPseudoprime.probablePrime](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/FrobeniusPseudoprime.lean)
-/
@[path]
private lemma isFrobeniusPseudoprime_probablePrime_path
  {n : ℕ}
  {f : _root_.Polynomial ℤ}
-- given
  (h : IsFrobeniusPseudoprime n f) :
-- imply
  IsFrobeniusProbablePrime n f :=
-- proof
  Nat.IsFrobeniusPseudoprime.probablePrime h


-- created on 2026-10-20
-- updated on 2026-12-14
