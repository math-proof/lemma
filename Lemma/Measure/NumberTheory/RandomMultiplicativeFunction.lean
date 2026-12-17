module
public import Initialize.Tactic.Attr.Basic
public import Notation.Algebra.Power
public import Notation.Analysis.Real.Numbers
public import Def.Probability.NumberTheory.RandomMultiplicativeFunction.Part2
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open MeasureTheory ProbabilityTheory ArithmeticFunction
open scoped ENNReal
open MetaMathlibExt.RandomMultiplicativeFunction


/--
[rademacherMeasure_singleton](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Probability/NumberTheory/RandomMultiplicativeFunction.lean)
-/
@[path]
private lemma main
  {x : ℤˣ} :
-- imply
  rademacherMeasure {x} = (2 : ℝ₊)⁻¹ := by
-- proof
  have hs : MeasurableSet ({x} : Set ℤˣ) := by
    have h_coe : Measurable (fun u : ℤˣ => (u : ℤ)) :=
      measurable_iff_comap_le.2 le_rfl
    have h_eq : ({x} : Set ℤˣ) =
      (fun u : ℤˣ => (u : ℤ)) ⁻¹' ({(x : ℤ)} : Set ℤ) := by
      ext u
      simp [Units.ext_iff]
    rw [h_eq]
    exact h_coe (measurableSet_singleton _)
  rw [rademacherMeasure, PMF.toMeasure_ofFintype_apply _ _ hs]
  fin_cases x <;> simp [Set.indicator, tsum_fintype, Fintype.card_units_int]

/--
[exists_rademacherFamily](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Probability/NumberTheory/RandomMultiplicativeFunction.lean)
-/
@[path]
private lemma exists_rademacherFamily_path :
-- imply
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (X : Nat.Primes → Ω → ℤˣ),
    IsRademacherFamily μ X ∧ IsProbabilityMeasure μ := by
-- proof
  obtain ⟨Ω, hM, μ, X, hMeas, hLaw, hIndep, hProb⟩ :=
    exists_iid Nat.Primes rademacherMeasure
  exact ⟨Ω, hM, μ, X, ⟨hMeas, hLaw, hIndep⟩, hProb⟩

/--
[primeSignNat_prime](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Probability/NumberTheory/RandomMultiplicativeFunction.lean)
-/
@[path]
private lemma primeSignNat_prime_path
  {X : Nat.Primes → Ω → ℤˣ}
  {p : ℕ}
  {ω : Ω}
-- given
  (h' : Nat.Prime p) :
-- imply
  primeSignNat X p ω = (X ⟨p, h'⟩ ω : ℤ) := by
-- proof
  simp [primeSignNat, h']

/--
[primeSignNat_not_prime](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Probability/NumberTheory/RandomMultiplicativeFunction.lean)
-/
@[path]
private lemma primeSignNat_not_prime_path
  {X : Nat.Primes → Ω → ℤˣ}
  {n : ℕ}
  {ω : Ω}
-- given
  (h₀ : ¬Nat.Prime n) :
-- imply
  primeSignNat X n ω = 1 := by
-- proof
  simp [primeSignNat, h₀]

/--
[IsRademacherFamily.measurable_primeSignNat](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Probability/NumberTheory/RandomMultiplicativeFunction.lean)
-/
@[path]
private lemma measurable_primeSignNat_path
  [MeasurableSpace Ω]
  {μ : Measure Ω}
  {X : Nat.Primes → Ω → ℤˣ}
  {n : ℕ}
-- given
  (h : IsRademacherFamily μ X) :
-- imply
  Measurable (primeSignNat X n) := by
-- proof
  if h₀ : Nat.Prime n then
    have h_coe : Measurable (fun u : ℤˣ => (u : ℤ)) :=
      measurable_iff_comap_le.2 le_rfl
    have h_eq : primeSignNat X n = fun ω => (X ⟨n, h₀⟩ ω : ℤ) := by
      funext ω
      exact primeSignNat_prime_path h₀
    rw [h_eq]
    exact h_coe.comp (h.1 ⟨n, h₀⟩)
  else
    have h_eq : primeSignNat X n = fun _ => 1 := by
      funext ω
      exact primeSignNat_not_prime_path h₀
    simp [h_eq]

/--
[rademacherFunction_apply](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Probability/NumberTheory/RandomMultiplicativeFunction.lean)
-/
@[path]
private lemma rademacherFunction_apply_path
  {X : Nat.Primes → Ω → ℤˣ}
  {ω : Ω}
  {n : ℕ}
-- given
  (h₀ : n ≠ 0) :
-- imply
  rademacherFunction X ω n =
    (moebius n : ℤ)² * ∏ p ∈ n.primeFactors, primeSignNat X p ω := by
-- proof
  simp [rademacherFunction, pmul_apply, prodPrimeFactors_apply h₀, pow_two]

/--
[rademacherFunction_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Probability/NumberTheory/RandomMultiplicativeFunction.lean)
-/
@[path]
private lemma rademacherFunction_one_path
  {X : Nat.Primes → Ω → ℤˣ}
  {ω : Ω} :
-- imply
  rademacherFunction X ω 1 = 1 := by
-- proof
  have h1 : (1 : ℕ) ≠ 0 := by decide
  simp [rademacherFunction_apply_path h1]

/--
[rademacherFunction_eq_prod_of_squarefree](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Probability/NumberTheory/RandomMultiplicativeFunction.lean)
-/
@[path]
private lemma rademacherFunction_eq_prod_of_squarefree_path
  {X : Nat.Primes → Ω → ℤˣ}
  {ω : Ω}
  {n : ℕ}
-- given
  (h₀ : Squarefree n) :
-- imply
  rademacherFunction X ω n = ∏ p ∈ n.primeFactors, primeSignNat X p ω := by
-- proof
  rw [rademacherFunction_apply_path h₀.ne_zero, moebius_sq_eq_one_of_squarefree h₀, one_mul]

/--
[rademacherFunction_eq_zero_of_not_squarefree](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Probability/NumberTheory/RandomMultiplicativeFunction.lean)
-/
@[path]
private lemma rademacherFunction_eq_zero_of_not_squarefree_path
  {X : Nat.Primes → Ω → ℤˣ}
  {ω : Ω}
  {n : ℕ}
-- given
  (h₀ : ¬Squarefree n) :
-- imply
  rademacherFunction X ω n = 0 := by
-- proof
  if hn0 : n = 0 then
    simp [hn0]
  else
    simp [rademacherFunction_apply_path hn0, moebius_eq_zero_of_not_squarefree h₀]

/--
[isMultiplicative_rademacherFunction](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Probability/NumberTheory/RandomMultiplicativeFunction.lean)
-/
@[path]
private lemma isMultiplicative_rademacherFunction_path
  {X : Nat.Primes → Ω → ℤˣ}
  {ω : Ω} :
-- imply
  IsMultiplicative (rademacherFunction X ω) :=
-- proof
  (isMultiplicative_moebius.pmul isMultiplicative_moebius).pmul
    (IsMultiplicative.prodPrimeFactors _)

/--
[rademacherFunction_prime](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Probability/NumberTheory/RandomMultiplicativeFunction.lean)
-/
@[path]
private lemma rademacherFunction_prime_path
  {X : Nat.Primes → Ω → ℤˣ}
  {ω : Ω}
  {p : ℕ}
-- given
  (h' : Nat.Prime p) :
-- imply
  rademacherFunction X ω p = primeSignNat X p ω := by
-- proof
  have hpf : p.primeFactors = {p} := by
    simpa using Nat.primeFactors_prime_pow (p := p) (k := 1) (by decide) h'
  rw [rademacherFunction_eq_prod_of_squarefree_path h'.squarefree, hpf, Finset.prod_singleton]

/--
[rademacherFunction_prime_sq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Probability/NumberTheory/RandomMultiplicativeFunction.lean)
-/
@[path]
private lemma rademacherFunction_prime_sq_path
  {X : Nat.Primes → Ω → ℤˣ}
  {ω : Ω}
  {p : ℕ}
-- given
  (h' : Nat.Prime p) :
-- imply
  rademacherFunction X ω (p²) = 0 := by
-- proof
  apply rademacherFunction_eq_zero_of_not_squarefree_path
  rw [Nat.squarefree_pow_iff h'.ne_one (by decide : 2 ≠ 0)]
  simp

/--
[IsRademacherFamily.measurable_rademacherFunction](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Probability/NumberTheory/RandomMultiplicativeFunction.lean)
-/
@[path]
private lemma measurable_rademacherFunction_path
  [MeasurableSpace Ω]
  {μ : Measure Ω}
  {X : Nat.Primes → Ω → ℤˣ}
  {n : ℕ}
-- given
  (h : IsRademacherFamily μ X) :
-- imply
  Measurable (fun ω => rademacherFunction X ω n) := by
-- proof
  if h₀ : n = 0 then
    subst n
    simp
  else
    have hprod : Measurable (fun ω => ∏ p ∈ n.primeFactors, primeSignNat X p ω) :=
      Finset.measurable_prod n.primeFactors fun p _ =>
        measurable_primeSignNat_path h (n := p)
    have h_eq : (fun ω => rademacherFunction X ω n) =
      fun ω => (moebius n : ℤ)² * ∏ p ∈ n.primeFactors, primeSignNat X p ω := by
      funext ω
      exact rademacherFunction_apply_path h₀
    rw [h_eq]
    exact measurable_const.mul hprod


public abbrev MetaMathlibExt.RandomMultiplicativeFunction.rademacherMeasure_singleton
  {x : ℤˣ} :
-- imply
  rademacherMeasure {x} = (2 : ℝ₊)⁻¹ := by
-- proof
  exact main (x := x)

public abbrev MetaMathlibExt.RandomMultiplicativeFunction.exists_rademacherFamily :
-- imply
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (X : Nat.Primes → Ω → ℤˣ),
    IsRademacherFamily μ X ∧ IsProbabilityMeasure μ := by
-- proof
  exact exists_rademacherFamily_path

public abbrev MetaMathlibExt.RandomMultiplicativeFunction.primeSignNat_prime
  {X : Nat.Primes → Ω → ℤˣ}
  {p : ℕ}
  {ω : Ω}
-- given
  (hp : Nat.Prime p) :
-- imply
  primeSignNat X p ω = (X ⟨p, hp⟩ ω : ℤ) := by
-- proof
  exact primeSignNat_prime_path (X := X) (p := p) (ω := ω) hp

public abbrev MetaMathlibExt.RandomMultiplicativeFunction.primeSignNat_not_prime
  {X : Nat.Primes → Ω → ℤˣ}
  {n : ℕ}
  {ω : Ω}
-- given
  (hn : ¬Nat.Prime n) :
-- imply
  primeSignNat X n ω = 1 := by
-- proof
  exact primeSignNat_not_prime_path (X := X) (n := n) (ω := ω) hn

public abbrev MetaMathlibExt.RandomMultiplicativeFunction.IsRademacherFamily.measurable_primeSignNat
  [MeasurableSpace Ω]
  {μ : Measure Ω}
  {X : Nat.Primes → Ω → ℤˣ}
  {n : ℕ}
-- given
  (hX : IsRademacherFamily μ X) :
-- imply
  Measurable (primeSignNat X n) := by
-- proof
  exact measurable_primeSignNat_path (μ := μ) (X := X) (n := n) hX

public abbrev MetaMathlibExt.RandomMultiplicativeFunction.rademacherFunction_apply
  {X : Nat.Primes → Ω → ℤˣ}
  {ω : Ω}
  {n : ℕ}
-- given
  (hn : n ≠ 0) :
-- imply
  rademacherFunction X ω n =
    (moebius n : ℤ)² * ∏ p ∈ n.primeFactors, primeSignNat X p ω := by
-- proof
  exact rademacherFunction_apply_path (X := X) (ω := ω) (n := n) hn

public abbrev MetaMathlibExt.RandomMultiplicativeFunction.rademacherFunction_one
  {X : Nat.Primes → Ω → ℤˣ}
  {ω : Ω} :
-- imply
  rademacherFunction X ω 1 = 1 := by
-- proof
  exact rademacherFunction_one_path (X := X) (ω := ω)

public abbrev MetaMathlibExt.RandomMultiplicativeFunction.rademacherFunction_eq_prod_of_squarefree
  {X : Nat.Primes → Ω → ℤˣ}
  {ω : Ω}
  {n : ℕ}
-- given
  (hn : Squarefree n) :
-- imply
  rademacherFunction X ω n = ∏ p ∈ n.primeFactors, primeSignNat X p ω := by
-- proof
  exact rademacherFunction_eq_prod_of_squarefree_path (X := X) (ω := ω) (n := n) hn

public abbrev MetaMathlibExt.RandomMultiplicativeFunction.rademacherFunction_eq_zero_of_not_squarefree
  {X : Nat.Primes → Ω → ℤˣ}
  {ω : Ω}
  {n : ℕ}
-- given
  (hn : ¬Squarefree n) :
-- imply
  rademacherFunction X ω n = 0 := by
-- proof
  exact rademacherFunction_eq_zero_of_not_squarefree_path (X := X) (ω := ω) (n := n) hn

public abbrev MetaMathlibExt.RandomMultiplicativeFunction.isMultiplicative_rademacherFunction
  {X : Nat.Primes → Ω → ℤˣ}
  {ω : Ω} :
-- imply
  IsMultiplicative (rademacherFunction X ω) :=
-- proof
  isMultiplicative_rademacherFunction_path (X := X) (ω := ω)

public abbrev MetaMathlibExt.RandomMultiplicativeFunction.rademacherFunction_prime
  {X : Nat.Primes → Ω → ℤˣ}
  {ω : Ω}
  {p : ℕ}
-- given
  (hp : Nat.Prime p) :
-- imply
  rademacherFunction X ω p = primeSignNat X p ω := by
-- proof
  exact rademacherFunction_prime_path (X := X) (ω := ω) (p := p) hp

public abbrev MetaMathlibExt.RandomMultiplicativeFunction.rademacherFunction_prime_sq
  {X : Nat.Primes → Ω → ℤˣ}
  {ω : Ω}
  {p : ℕ}
-- given
  (hp : Nat.Prime p) :
-- imply
  rademacherFunction X ω (p²) = 0 := by
-- proof
  exact rademacherFunction_prime_sq_path (X := X) (ω := ω) (p := p) hp

public abbrev MetaMathlibExt.RandomMultiplicativeFunction.IsRademacherFamily.measurable_rademacherFunction
  [MeasurableSpace Ω]
  {μ : Measure Ω}
  {X : Nat.Primes → Ω → ℤˣ}
  {n : ℕ}
-- given
  (hX : IsRademacherFamily μ X) :
-- imply
  Measurable (fun ω => rademacherFunction X ω n) := by
-- proof
  exact measurable_rademacherFunction_path (μ := μ) (X := X) (n := n) hX


-- created on 2026-10-20
-- updated on 2026-12-17

