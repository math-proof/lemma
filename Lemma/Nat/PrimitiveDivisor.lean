module
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.PrimitiveDivisor
open IntegerSequence


public abbrev IntegerSequence.IsPrimitiveDivisor.one_le
  {a : ℕ → ℤ}
  {m u : ℕ}
-- given
  (h : IsPrimitiveDivisor a m u) :
-- imply
  1 ≤ m :=
-- proof
  h.1

public abbrev IntegerSequence.IsPrimitiveDivisor.two_le
  {a : ℕ → ℤ}
  {m u : ℕ}
-- given
  (h : IsPrimitiveDivisor a m u) :
-- imply
  2 ≤ u :=
-- proof
  h.2.1

public abbrev IntegerSequence.IsPrimitiveDivisor.dvd
  {a : ℕ → ℤ}
  {m u : ℕ}
-- given
  (h : IsPrimitiveDivisor a m u) :
-- imply
  (u : ℤ) ∣ a m :=
-- proof
  h.2.2.1

public abbrev IntegerSequence.IsPrimitiveDivisor.not_dvd_of_lt
  {a : ℕ → ℤ}
  {m u s : ℕ}
-- given
  (h : IsPrimitiveDivisor a m u)
  (hs : 1 ≤ s)
  (hsm : s < m) :
-- imply
  ¬ (u : ℤ) ∣ a s :=
-- proof
  h.2.2.2 s hs hsm

public abbrev IntegerSequence.IsPrimitivePrimeDivisor.prime
  {a : ℕ → ℤ}
  {m u : ℕ}
-- given
  (h : IsPrimitivePrimeDivisor a m u) :
-- imply
  Nat.Prime u :=
-- proof
  h.1

public abbrev IntegerSequence.IsPrimitivePrimeDivisor.toIsPrimitiveDivisor
  {a : ℕ → ℤ}
  {m u : ℕ}
-- given
  (h : IsPrimitivePrimeDivisor a m u) :
-- imply
  IsPrimitiveDivisor a m u :=
-- proof
  h.2

public abbrev IntegerSequence.IsPrimitivePrimeDivisor.one_le
  {a : ℕ → ℤ}
  {m u : ℕ}
-- given
  (h : IsPrimitivePrimeDivisor a m u) :
-- imply
  1 ≤ m :=
-- proof
  h.toIsPrimitiveDivisor.one_le

public abbrev IntegerSequence.IsPrimitivePrimeDivisor.two_le
  {a : ℕ → ℤ}
  {m u : ℕ}
-- given
  (h : IsPrimitivePrimeDivisor a m u) :
-- imply
  2 ≤ u :=
-- proof
  h.toIsPrimitiveDivisor.two_le

public abbrev IntegerSequence.IsPrimitivePrimeDivisor.dvd
  {a : ℕ → ℤ}
  {m u : ℕ}
-- given
  (h : IsPrimitivePrimeDivisor a m u) :
-- imply
  (u : ℤ) ∣ a m :=
-- proof
  h.toIsPrimitiveDivisor.dvd

public abbrev IntegerSequence.IsPrimitivePrimeDivisor.not_dvd_of_lt
  {a : ℕ → ℤ}
  {m u s : ℕ}
-- given
  (h : IsPrimitivePrimeDivisor a m u)
  (hs : 1 ≤ s)
  (hsm : s < m) :
-- imply
  ¬ (u : ℤ) ∣ a s :=
-- proof
  h.toIsPrimitiveDivisor.not_dvd_of_lt hs hsm

public abbrev IntegerSequence.isPrimitivePrimeDivisor_iff
  {a : ℕ → ℤ}
  {m u : ℕ} :
-- imply
  IsPrimitivePrimeDivisor a m u ↔
    Nat.Prime u ∧ 1 ≤ m ∧ 2 ≤ u ∧ (u : ℤ) ∣ a m ∧
    ∀ s : ℕ, 1 ≤ s → s < m → ¬ (u : ℤ) ∣ a s :=
-- proof
  Iff.rfl

public abbrev IntegerSequence.IsPrimitiveDivisor.le_of_dvd
  {a : ℕ → ℤ}
  {m u n : ℕ}
-- given
  (hm : IsPrimitiveDivisor a m u)
  (hn : 1 ≤ n)
  (hdvd : (u : ℤ) ∣ a n) :
-- imply
  m ≤ n := by
-- proof
  by_contra hmn
  exact hm.not_dvd_of_lt hn (by omega) hdvd

public abbrev IntegerSequence.IsPrimitiveDivisor.unique
  {a : ℕ → ℤ}
  {m n u : ℕ}
-- given
  (hm : IsPrimitiveDivisor a m u)
  (hn : IsPrimitiveDivisor a n u) :
-- imply
  m = n :=
-- proof
  le_antisymm (hm.le_of_dvd hn.one_le hn.dvd) (hn.le_of_dvd hm.one_le hm.dvd)

public abbrev IntegerSequence.IsPrimitivePrimeDivisor.unique
  {a : ℕ → ℤ}
  {m n u : ℕ}
-- given
  (hm : IsPrimitivePrimeDivisor a m u)
  (hn : IsPrimitivePrimeDivisor a n u) :
-- imply
  m = n :=
-- proof
  hm.toIsPrimitiveDivisor.unique hn.toIsPrimitiveDivisor


/--
[IsPrimitiveDivisor.one_le](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PrimitiveDivisor.lean)
-/
@[path]
private lemma main
  {a : ℕ → ℤ}
  {m u : ℕ}
-- given
  (h : IsPrimitiveDivisor a m u) :
-- imply
  m ≥ 1 :=
-- proof
  h.one_le

/--
[IsPrimitiveDivisor.two_le](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PrimitiveDivisor.lean)
-/
@[path]
private lemma isPrimitiveDivisor_two_le
  {a : ℕ → ℤ}
  {m u : ℕ}
-- given
  (h : IsPrimitiveDivisor a m u) :
-- imply
  u ≥ 2 :=
-- proof
  h.two_le

/--
[IsPrimitiveDivisor.dvd](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PrimitiveDivisor.lean)
-/
@[path]
private lemma isPrimitiveDivisor_dvd
  {a : ℕ → ℤ}
  {m u : ℕ}
-- given
  (h : IsPrimitiveDivisor a m u) :
-- imply
  (u : ℤ) ∣ a m :=
-- proof
  h.dvd

/--
[IsPrimitiveDivisor.not_dvd_of_lt](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PrimitiveDivisor.lean)
-/
@[path]
private lemma isPrimitiveDivisor_not_dvd_of_lt
  {a : ℕ → ℤ}
  {m u s : ℕ}
-- given
  (h : IsPrimitiveDivisor a m u)
  (h₀ : s ≥ 1)
  (h₁ : s < m) :
-- imply
  ¬ (u : ℤ) ∣ a s :=
-- proof
  h.not_dvd_of_lt h₀ h₁

/--
[IsPrimitivePrimeDivisor.prime](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PrimitiveDivisor.lean)
-/
@[path]
private lemma isPrimitivePrimeDivisor_prime
  {a : ℕ → ℤ}
  {m u : ℕ}
-- given
  (h : IsPrimitivePrimeDivisor a m u) :
-- imply
  Nat.Prime u :=
-- proof
  h.prime

/--
[IsPrimitivePrimeDivisor.toIsPrimitiveDivisor](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PrimitiveDivisor.lean)
-/
@[path]
private lemma isPrimitivePrimeDivisor_toIsPrimitiveDivisor
  {a : ℕ → ℤ}
  {m u : ℕ}
-- given
  (h : IsPrimitivePrimeDivisor a m u) :
-- imply
  IsPrimitiveDivisor a m u :=
-- proof
  h.toIsPrimitiveDivisor

/--
[IsPrimitivePrimeDivisor.one_le](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PrimitiveDivisor.lean)
-/
@[path]
private lemma isPrimitivePrimeDivisor_one_le
  {a : ℕ → ℤ}
  {m u : ℕ}
-- given
  (h : IsPrimitivePrimeDivisor a m u) :
-- imply
  m ≥ 1 :=
-- proof
  h.one_le

/--
[IsPrimitivePrimeDivisor.two_le](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PrimitiveDivisor.lean)
-/
@[path]
private lemma isPrimitivePrimeDivisor_two_le
  {a : ℕ → ℤ}
  {m u : ℕ}
-- given
  (h : IsPrimitivePrimeDivisor a m u) :
-- imply
  u ≥ 2 :=
-- proof
  h.two_le

/--
[IsPrimitivePrimeDivisor.dvd](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PrimitiveDivisor.lean)
-/
@[path]
private lemma isPrimitivePrimeDivisor_dvd
  {a : ℕ → ℤ}
  {m u : ℕ}
-- given
  (h : IsPrimitivePrimeDivisor a m u) :
-- imply
  (u : ℤ) ∣ a m :=
-- proof
  h.dvd

/--
[IsPrimitivePrimeDivisor.not_dvd_of_lt](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PrimitiveDivisor.lean)
-/
@[path]
private lemma isPrimitivePrimeDivisor_not_dvd_of_lt
  {a : ℕ → ℤ}
  {m u s : ℕ}
-- given
  (h : IsPrimitivePrimeDivisor a m u)
  (h₀ : s ≥ 1)
  (h₁ : s < m) :
-- imply
  ¬ (u : ℤ) ∣ a s :=
-- proof
  h.toIsPrimitiveDivisor.not_dvd_of_lt h₀ h₁

/--
[isPrimitivePrimeDivisor_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PrimitiveDivisor.lean)
-/
@[path]
private lemma isPrimitivePrimeDivisor_iff
  {a : ℕ → ℤ}
  {m u : ℕ} :
-- imply
  IsPrimitivePrimeDivisor a m u ↔
    Nat.Prime u ∧ m ≥ 1 ∧ u ≥ 2 ∧ (u : ℤ) ∣ a m ∧
    ∀ s : ℕ, s ≥ 1 → s < m → ¬ (u : ℤ) ∣ a s :=
-- proof
  IntegerSequence.isPrimitivePrimeDivisor_iff

/--
[IsPrimitiveDivisor.le_of_dvd](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PrimitiveDivisor.lean)
-/
@[path]
private lemma isPrimitiveDivisor_le_of_dvd
  {a : ℕ → ℤ}
  {m u n : ℕ}
-- given
  (h₀ : IsPrimitiveDivisor a m u)
  (h₁ : n ≥ 1)
  (h₂ : (u : ℤ) ∣ a n) :
-- imply
  m ≤ n :=
-- proof
  h₀.le_of_dvd h₁ h₂

/--
[IsPrimitiveDivisor.unique](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PrimitiveDivisor.lean)
-/
@[path]
private lemma isPrimitiveDivisor_unique
  {a : ℕ → ℤ}
  {m n u : ℕ}
-- given
  (h₀ : IsPrimitiveDivisor a m u)
  (h₁ : IsPrimitiveDivisor a n u) :
-- imply
  m = n :=
-- proof
  h₀.unique h₁

/--
[IsPrimitivePrimeDivisor.unique](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PrimitiveDivisor.lean)
-/
@[path]
private lemma isPrimitivePrimeDivisor_unique
  {a : ℕ → ℤ}
  {m n u : ℕ}
-- given
  (h₀ : IsPrimitivePrimeDivisor a m u)
  (h₁ : IsPrimitivePrimeDivisor a n u) :
-- imply
  m = n :=
-- proof
  h₀.unique h₁


-- created on 2026-10-20
-- updated on 2026-12-16
