module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.UnitaryDivisor.Part2
open Nat


public abbrev Nat.mem_unitaryDivisors
  {n d : ℕ} :
-- imply
  d ∈ unitaryDivisors n ↔ d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
-- proof
  simp [unitaryDivisors, Nat.mem_divisors, and_assoc]

public abbrev Nat.unitaryDivisors_zero
  :
-- imply
  unitaryDivisors 0 = ∅ := by
-- proof
  simp [unitaryDivisors]

public abbrev Nat.coprime_div_of_mem_unitaryDivisors
  {n d : ℕ}
-- given
  (h : d ∈ unitaryDivisors n) :
-- imply
  d.Coprime (n / d) :=
-- proof
  (Nat.mem_unitaryDivisors.mp h).2.2

public abbrev Nat.sigmaStar_eq_sum
  {n : ℕ} :
-- imply
  sigmaStar n = ∑ d ∈ unitaryDivisors n, d :=
-- proof
  rfl

public abbrev Nat.sigmaStar_zero
  :
-- imply
  sigmaStar 0 = 0 := by
-- proof
  simp [sigmaStar, unitaryDivisors]

public abbrev Set.isPrimitiveByDivisibility_iff
  {S : Set ℕ}
  {n : ℕ} :
-- imply
  S.IsPrimitiveByDivisibility n ↔
      n ∈ S ∧ ∀ {d : ℕ}, d ∣ n → d < n → d ∉ S := by
-- proof
  constructor
  ·
    rintro ⟨hn, hdisjoint⟩
    refine ⟨hn, fun {d} hdvd hdlt hdS => ?_⟩
    exact Set.disjoint_left.mp hdisjoint (Nat.mem_properDivisors.mpr ⟨hdvd, hdlt⟩) hdS
  ·
    rintro ⟨hn, hminimal⟩
    refine ⟨hn, Set.disjoint_left.mpr ?_⟩
    intro d hdproper hdS
    exact hminimal (Nat.mem_properDivisors.mp hdproper).1
      (Nat.mem_properDivisors.mp hdproper).2 hdS

public abbrev Set.IsPrimitiveByDivisibility.mem
  {S : Set ℕ}
  {n : ℕ}
-- given
  (h : S.IsPrimitiveByDivisibility n) :
-- imply
  n ∈ S :=
-- proof
  h.1

public abbrev Set.IsPrimitiveByDivisibility.not_mem_of_dvd_lt
  {S : Set ℕ}
  {n d : ℕ}
-- given
  (h : S.IsPrimitiveByDivisibility n)
  (hdvd : d ∣ n)
  (hdn : d < n) :
-- imply
  d ∉ S := by
-- proof
  intro hd
  exact Set.isPrimitiveByDivisibility_iff.mp h |>.2 hdvd hdn hd

public abbrev dvd_of_mem_unitaryDivisors_eq
  {n d : ℕ}
-- given
  (h : d ∈ unitaryDivisors n) :
-- imply
  d ∣ n := by
-- proof
  exact Nat.dvd_of_mem_unitaryDivisors h


/--
[mem_unitaryDivisors](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/UnitaryDivisor.lean)
-/
@[path]
private lemma main
  {n d : ℕ} :
-- imply
  d ∈ unitaryDivisors n ↔ d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) :=
-- proof
  Nat.mem_unitaryDivisors

/--
[unitaryDivisors_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/UnitaryDivisor.lean)
-/
@[path]
private lemma unitaryDivisors_zero
  :
-- imply
  unitaryDivisors 0 = ∅ :=
-- proof
  Nat.unitaryDivisors_zero

/--
[coprime_div_of_mem_unitaryDivisors](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/UnitaryDivisor.lean)
-/
@[path]
private lemma coprime_div_of_mem_unitaryDivisors
  {n d : ℕ}
-- given
  (h : d ∈ unitaryDivisors n) :
-- imply
  d.Coprime (n / d) :=
-- proof
  Nat.coprime_div_of_mem_unitaryDivisors h

/--
[sigmaStar_eq_sum](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/UnitaryDivisor.lean)
-/
@[path]
private lemma sigmaStar_eq_sum
  {n : ℕ} :
-- imply
  sigmaStar n = ∑ d ∈ unitaryDivisors n, d :=
-- proof
  Nat.sigmaStar_eq_sum

/--
[sigmaStar_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/UnitaryDivisor.lean)
-/
@[path]
private lemma sigmaStar_zero
  :
-- imply
  sigmaStar 0 = 0 :=
-- proof
  Nat.sigmaStar_zero

/--
[isPrimitiveByDivisibility_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/UnitaryDivisor.lean)
-/
@[path]
private lemma isPrimitiveByDivisibility_iff
  {S : Set ℕ}
  {n : ℕ} :
-- imply
  S.IsPrimitiveByDivisibility n ↔
      n ∈ S ∧ ∀ {d : ℕ}, d ∣ n → d < n → d ∉ S :=
-- proof
  Set.isPrimitiveByDivisibility_iff

/--
[IsPrimitiveByDivisibility.mem](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/UnitaryDivisor.lean)
-/
@[path]
private lemma mem
  {S : Set ℕ}
  {n : ℕ}
-- given
  (h : S.IsPrimitiveByDivisibility n) :
-- imply
  n ∈ S :=
-- proof
  Set.IsPrimitiveByDivisibility.mem h

/--
[IsPrimitiveByDivisibility.not_mem_of_dvd_lt](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/UnitaryDivisor.lean)
-/
@[path]
private lemma not_mem_of_dvd_lt
  {S : Set ℕ}
  {n d : ℕ}
-- given
  (h : S.IsPrimitiveByDivisibility n)
  (hdvd : d ∣ n)
  (hdn : d < n) :
-- imply
  d ∉ S :=
-- proof
  Set.IsPrimitiveByDivisibility.not_mem_of_dvd_lt h hdvd hdn

/--
[dvd_of_mem_unitaryDivisors](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/UnitaryDivisor.lean)
-/
@[path]
private lemma dvd_of_mem
  {n d : ℕ}
-- given
  (h : d ∈ unitaryDivisors n) :
-- imply
  d ∣ n :=
-- proof
  dvd_of_mem_unitaryDivisors_eq h


-- created on 2026-10-20
-- updated on 2026-12-13
