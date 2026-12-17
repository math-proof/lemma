module
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.RoughNumbers
open Nat


public abbrev Nat.isRough_iff
  {n k : ℕ} :
-- imply
  n.IsRough k ↔ n ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∣ n → k < p :=
-- proof
  Iff.rfl

public abbrev Nat.IsRough.ne_zero
  {n k : ℕ}
-- given
  (h : n.IsRough k) :
-- imply
  n ≠ 0 :=
-- proof
  h.1

public abbrev Nat.IsRough.pos
  {n k : ℕ}
-- given
  (h : n.IsRough k) :
-- imply
  0 < n :=
-- proof
  Nat.pos_of_ne_zero h.ne_zero

public abbrev Nat.IsRough.lt_of_prime_dvd
  {n k p : ℕ}
-- given
  (h : n.IsRough k)
  (hp : p.Prime)
  (hdvd : p ∣ n) :
-- imply
  k < p :=
-- proof
  h.2 p hp hdvd

public abbrev Nat.isRough_one
  {k : ℕ} :
-- imply
  (1 : ℕ).IsRough k :=
-- proof
  ⟨one_ne_zero, fun _ hp hdvd => (hp.ne_one (Nat.dvd_one.mp hdvd)).elim⟩

public abbrev Nat.Prime.isRough_iff
  {p k : ℕ}
-- given
  (hp : p.Prime) :
-- imply
  p.IsRough k ↔ k < p := by
-- proof
  constructor
  ·
    intro h
    exact h.lt_of_prime_dvd hp dvd_rfl
  ·
    intro hk
    refine ⟨hp.ne_zero, fun q hq hdvd => ?_⟩
    have heq : q = p := (prime_dvd_prime_iff_eq hq hp).mp hdvd
    rwa [heq]

public abbrev Nat.IsRough.of_dvd
  {m d k : ℕ}
-- given
  (h : m.IsRough k)
  (hdvd : d ∣ m)
  (hd : d ≠ 0) :
-- imply
  d.IsRough k :=
-- proof
  ⟨hd, fun _ hp hpd => h.lt_of_prime_dvd hp (hpd.trans hdvd)⟩

public abbrev Nat.isRough_mul
  {m n k : ℕ} :
-- imply
  (m * n).IsRough k ↔ m.IsRough k ∧ n.IsRough k := by
-- proof
  constructor
  ·
    intro h
    refine ⟨h.of_dvd (Nat.dvd_mul_right m n) ?_,
      h.of_dvd (Nat.dvd_mul_left n m) ?_⟩
    ·
      intro hm
      exact h.ne_zero (by rw [hm, zero_mul])
    ·
      intro hn
      exact h.ne_zero (by rw [hn, mul_zero])
  ·
    rintro ⟨hm, hn⟩
    refine ⟨mul_ne_zero hm.ne_zero hn.ne_zero, fun _ hp hdvd => ?_⟩
    rw [hp.dvd_mul] at hdvd
    exact hdvd.elim (hm.lt_of_prime_dvd hp) (hn.lt_of_prime_dvd hp)

public abbrev Nat.IsRough.mul
  {m n k : ℕ}
-- given
  (hm : m.IsRough k)
  (hn : n.IsRough k) :
-- imply
  (m * n).IsRough k :=
-- proof
  isRough_mul.mpr ⟨hm, hn⟩

public abbrev Nat.IsRough.of_le
  {n k l : ℕ}
-- given
  (h : n.IsRough k)
  (hle : l ≤ k) :
-- imply
  n.IsRough l :=
-- proof
  ⟨h.ne_zero, fun _ hp hdvd => lt_of_le_of_lt hle (h.lt_of_prime_dvd hp hdvd)⟩

public abbrev Nat.IsRough.eq_one_of_mem_smoothNumbers
  {n k : ℕ}
-- given
  (hrough : n.IsRough k)
  (hsmooth : n ∈ smoothNumbers (k + 1)) :
-- imply
  n = 1 := by
-- proof
  by_contra hn1
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hn1
  have hlt1 : k < p := hrough.lt_of_prime_dvd hp hpdvd
  rw [Nat.mem_smoothNumbers] at hsmooth
  have hmem : p ∈ Nat.primeFactorsList n :=
    (Nat.mem_primeFactorsList hrough.ne_zero).mpr ⟨hp, hpdvd⟩
  have hlt2 : p < k + 1 := hsmooth.2 p hmem
  omega

public abbrev Nat.IsRough.mem_roughNumbersUpTo
  {n N k : ℕ}
-- given
  (h : n.IsRough k)
  (hle : n ≤ N)
  (hn1 : n ≠ 1) :
-- imply
  n ∈ roughNumbersUpTo N (k + 1) := by
-- proof
  rw [roughNumbersUpTo, Finset.mem_filter, Finset.mem_range]
  refine ⟨by omega, h.ne_zero, ?_⟩
  intro hsmooth
  exact hn1 (h.eq_one_of_mem_smoothNumbers hsmooth)

public abbrev Nat.isRough_iff_primeFactorsList_eq
  {n k : ℕ} :
-- imply
  n.IsRough k ↔ n ≠ 0 ∧ ∀ p ∈ primeFactorsList n, k < p := by
-- proof
  constructor
  ·
    intro h
    refine ⟨h.ne_zero, fun p hp => ?_⟩
    exact h.lt_of_prime_dvd (prime_of_mem_primeFactorsList hp)
      (dvd_of_mem_primeFactorsList hp)
  ·
    intro h
    refine ⟨h.1, fun p hp hdvd => ?_⟩
    exact h.2 p ((mem_primeFactorsList h.1).mpr ⟨hp, hdvd⟩)

/--
[isRough_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/RoughNumbers.lean)
-/
@[path]
private lemma main
  {n k : ℕ} :
-- imply
  n.IsRough k ↔ n ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∣ n → k < p :=
-- proof
  Nat.isRough_iff

/--
[IsRough.ne_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/RoughNumbers.lean)
-/
@[path]
private lemma ne_zero
  {n k : ℕ}
-- given
  (h₀ : n.IsRough k) :
-- imply
  n ≠ 0 :=
-- proof
  Nat.IsRough.ne_zero h₀

/--
[IsRough.pos](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/RoughNumbers.lean)
-/
@[path]
private lemma pos
  {n k : ℕ}
-- given
  (h₀ : n.IsRough k) :
-- imply
  n > 0 :=
-- proof
  Nat.IsRough.pos h₀

/--
[IsRough.lt_of_prime_dvd](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/RoughNumbers.lean)
-/
@[path]
private lemma lt_of_prime_dvd
  {n k p : ℕ}
-- given
  (h₀ : n.IsRough k)
  (h₁ : p.Prime)
  (h₂ : p ∣ n) :
-- imply
  k < p :=
-- proof
  Nat.IsRough.lt_of_prime_dvd h₀ h₁ h₂

/--
[isRough_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/RoughNumbers.lean)
-/
@[path]
private lemma isRough_one
  {k : ℕ} :
-- imply
  (1 : ℕ).IsRough k :=
-- proof
  Nat.isRough_one

/--
[Prime.isRough_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/RoughNumbers.lean)
-/
@[path]
private lemma prime_isRough_iff
  {p k : ℕ}
-- given
  (h₀ : p.Prime) :
-- imply
  p.IsRough k ↔ k < p :=
-- proof
  Nat.Prime.isRough_iff h₀

/--
[IsRough.of_dvd](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/RoughNumbers.lean)
-/
@[path]
private lemma of_dvd
  {m d k : ℕ}
-- given
  (h₀ : m.IsRough k)
  (h₁ : d ∣ m)
  (h₂ : d ≠ 0) :
-- imply
  d.IsRough k :=
-- proof
  Nat.IsRough.of_dvd h₀ h₁ h₂

/--
[isRough_mul](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/RoughNumbers.lean)
-/
@[path]
private lemma isRough_mul
  {m n k : ℕ} :
-- imply
  (m * n).IsRough k ↔ m.IsRough k ∧ n.IsRough k :=
-- proof
  Nat.isRough_mul

/--
[IsRough.mul](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/RoughNumbers.lean)
-/
@[path]
private lemma mul
  {m n k : ℕ}
-- given
  (h₀ : m.IsRough k)
  (h₁ : n.IsRough k) :
-- imply
  (m * n).IsRough k :=
-- proof
  Nat.IsRough.mul h₀ h₁

/--
[IsRough.of_le](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/RoughNumbers.lean)
-/
@[path]
private lemma of_le
  {n k l : ℕ}
-- given
  (h₀ : n.IsRough k)
  (h₁ : l ≤ k) :
-- imply
  n.IsRough l :=
-- proof
  Nat.IsRough.of_le h₀ h₁

/--
[IsRough.eq_one_of_mem_smoothNumbers](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/RoughNumbers.lean)
-/
@[path]
private lemma eq_one_of_mem_smoothNumbers
  {n k : ℕ}
-- given
  (h₀ : n.IsRough k)
  (h₁ : n ∈ smoothNumbers (k + 1)) :
-- imply
  n = 1 :=
-- proof
  Nat.IsRough.eq_one_of_mem_smoothNumbers h₀ h₁

/--
[IsRough.mem_roughNumbersUpTo](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/RoughNumbers.lean)
-/
@[path]
private lemma mem_roughNumbersUpTo
  {n N k : ℕ}
-- given
  (h₀ : n.IsRough k)
  (h₁ : n ≤ N)
  (h₂ : n ≠ 1) :
-- imply
  n ∈ roughNumbersUpTo N (k + 1) :=
-- proof
  Nat.IsRough.mem_roughNumbersUpTo h₀ h₁ h₂

/--
[isRough_iff_primeFactorsList](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/RoughNumbers.lean)
-/
@[path]
private lemma isRough_iff_primeFactorsList_eq
  {n k : ℕ} :
-- imply
  n.IsRough k ↔ n ≠ 0 ∧ ∀ p ∈ primeFactorsList n, k < p :=
-- proof
  Nat.isRough_iff_primeFactorsList_eq


-- created on 2026-10-20
-- updated on 2026-12-15
