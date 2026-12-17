module
public import Initialize.Tactic.Attr.Basic
public import Structure.v1.Atlas.TensorCategories.code.HigherDerivation
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open TensorCategories


/--
[HigherDerivationSystem.χ_one_mul](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/HigherDerivation.lean)
-/
@[path]
private lemma main
  {k A : Type w} [Field k] [Ring A] [Algebra k A]
  {ε : A →ₐ[k] k}
  {a b : A}
-- given
  (d : HigherDerivationSystem k A ε) :
-- imply
  d.χ 1 (a * b) = d.χ 1 a * ε b + ε a * d.χ 1 b := by
-- proof
  have h := d.χ_mul 1 a b
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_self,
    Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, Nat.sub_self,
    zero_add] at h
  rw [d.χ_zero] at h
  simp only [AlgHom.toLinearMap_apply] at h
  rw [h]; ring

/--
[χ_apply_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/HigherDerivation.lean)
-/
@[path]
private lemma χ_apply_zero_aux
  {k A : Type w} [Field k] [Ring A] [Algebra k A]
  {ε : A →ₐ[k] k}
-- given
  (d : HigherDerivationSystem k A ε)
  (a : A) :
-- imply
  d.χ 0 a = ε a := by
-- proof
  rw [d.χ_zero, AlgHom.toLinearMap_apply]

/--
[χ_one_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/HigherDerivation.lean)
-/
@[path]
private lemma χ_one_one_aux
  {k A : Type w} [Field k] [Ring A] [Algebra k A]
  {ε : A →ₐ[k] k}
-- given
  (d : HigherDerivationSystem k A ε) :
-- imply
  d.χ 1 1 = 0 := by
-- proof
  have h := d.χ_mul 1 1 1
  simp only [mul_one, Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_self,
    Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, Nat.sub_self, zero_add] at h
  rw [d.χ_zero] at h
  simp only [AlgHom.toLinearMap_apply, map_one, one_mul, mul_one] at h
  have := sub_eq_zero.mpr h; simp at this; exact this

/--
[χ_one_algebraMap](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/HigherDerivation.lean)
-/
@[path]
private lemma χ_one_algebraMap_aux
  {k A : Type w} [Field k] [Ring A] [Algebra k A]
  {ε : A →ₐ[k] k}
-- given
  (d : HigherDerivationSystem k A ε)
  (r : k) :
-- imply
  d.χ 1 (algebraMap k A r) = 0 := by
-- proof
  rw [Algebra.algebraMap_eq_smul_one, LinearMap.map_smul_of_tower, χ_one_one_aux d, smul_zero]

/--
[χ_pow_vanish](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/HigherDerivation.lean)
-/
@[path]
private lemma χ_pow_vanish_aux
  {k A : Type w} [Field k] [Ring A] [Algebra k A]
  {ε : A →ₐ[k] k}
  {a : A}
  {m n : ℕ}
-- given
  (d : HigherDerivationSystem k A ε)
  (h₀ : ε a = 0) (h : m < n) :
-- imply
  d.χ m (a ^ n) = 0 := by
-- proof
  induction n generalizing m with
  | zero => exact (Nat.not_lt_zero m h).elim
  | succ n ih =>
    rw [pow_succ', d.χ_mul m a (a ^ n)]
    apply Finset.sum_eq_zero
    intro j hj; rw [Finset.mem_range] at hj
    if hj0 : j = 0 then
      subst j
      simp [χ_apply_zero_aux d, h₀]
    else
      rw [ih (m := m - j) (by omega)]; ring

/--
[χ_pow_diagonal](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/HigherDerivation.lean)
-/
@[path]
private lemma χ_pow_diagonal_aux
  {k A : Type w} [Field k] [Ring A] [Algebra k A]
  {ε : A →ₐ[k] k}
  {a : A}
-- given
  (d : HigherDerivationSystem k A ε)
  (h₀ : ε a = 0) (n : ℕ) :
-- imply
  d.χ n (a ^ n) = (n.factorial : k) * d.χ 1 a ^ n := by
-- proof
  induction n with
  | zero => simp [χ_apply_zero_aux d, map_one]
  | succ n ih =>
    rw [pow_succ', d.χ_mul n.succ a (a ^ n)]
    have hsum : ∀ j < n + 2,
      (n.succ.choose j : k) * d.χ j a * d.χ (n + 1 - j) (a ^ n) =
      if j = 1 then
        (↑(n + 1) : k) * d.χ 1 a * ((↑n.factorial : k) * d.χ 1 a ^ n)
      else 0 := by
      intro j hj
      if hj1 : j = 1 then
        subst j
        simp [Nat.choose_one_right, ih]
      else
        simp only [hj1, ite_false]
        if hj0 : j = 0 then
          subst j
          simp [χ_apply_zero_aux d, h₀]
        else
          rw [χ_pow_vanish_aux d h₀ (by omega)]; ring
    rw [Finset.sum_congr rfl (fun j hj => hsum j (Finset.mem_range.mp hj)), Finset.sum_ite_eq']
    simp only [Finset.mem_range]
    rw [ite_eq_left (by omega : 1 < n + 2), Nat.factorial_succ, Nat.cast_mul, pow_succ]; ring

/--
[coeff_zero_of_sum_pow_eq_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/HigherDerivation.lean)
-/
@[path]
private lemma coeff_zero_of_sum_pow_eq_zero_aux
  {k A : Type w} [Field k] [Ring A] [Algebra k A]
  {ε : A →ₐ[k] k} [CharZero k]
  {a : A}
  {s : Finset ℕ}
  {g : ℕ → k}
  {i : ℕ}
  {d : HigherDerivationSystem k A ε}
-- given
  (h₀ : ε a = 0)
  (h₁ : d.χ 1 a ≠ 0)
  (h₂ : ∑ j ∈ s, g j • a ^ j = 0)
  (h₃ : i ∈ s) :
-- imply
  g i = 0 := by
-- proof
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have heval : ∑ j ∈ s, g j • d.χ i (a ^ j) = 0 := by
      have := congr_arg (d.χ i) h₂
      simp only [map_sum, LinearMap.map_smul_of_tower, map_zero] at this; exact this
    rw [← s.add_sum_erase _ h₃] at heval
    have : ∑ j ∈ s.erase i, g j • d.χ i (a ^ j) = 0 := by
      apply Finset.sum_eq_zero; intro j hj
      have hne := Finset.ne_of_mem_erase hj
      have hj'_mem := Finset.mem_of_mem_erase hj
      if hji : j < i then
        rw [ih j hji hj'_mem, zero_smul]
      else
        rw [χ_pow_vanish_aux d h₀ (by omega), smul_zero]
    rw [this, add_zero, χ_pow_diagonal_aux d h₀, smul_eq_mul] at heval
    exact (mul_eq_zero.mp heval).resolve_right
      (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) (pow_ne_zero _ h₁))

/--
[powers_linearIndependent](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/HigherDerivation.lean)
-/
@[path]
private lemma powers_linearIndependent_aux
  {k A : Type w} [Field k] [Ring A] [Algebra k A]
  {ε : A →ₐ[k] k} [CharZero k]
  {a : A}
  {d : HigherDerivationSystem k A ε}
-- given
  (h₀ : ε a = 0)
  (h₁ : d.χ 1 a ≠ 0) :
-- imply
  LinearIndependent k (fun n : ℕ => a ^ n) :=
-- proof
  linearIndependent_iff'.mpr fun _ _ hsum _ hi =>
    coeff_zero_of_sum_pow_eq_zero_aux (d := d) h₀ h₁ hsum hi

/--
[higher_derivation_vanishes](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/HigherDerivation.lean)
-/
@[path]
private lemma higher_derivation_vanishes_eq_aux
  {k A : Type w} [Field k] [Ring A] [Algebra k A] [CharZero k] [FiniteDimensional k A]
  {ε : A →ₐ[k] k}
-- given
  (d : HigherDerivationSystem k A ε) :
-- imply
  d.χ 1 = 0 := by
-- proof
  by_contra hne
  have hne' : ∃ a₀ : A, d.χ 1 a₀ ≠ 0 := by
    by_contra h; push Not at h; exact hne (LinearMap.ext h)
  obtain ⟨a₀, ha₀⟩ := hne'
  set a := a₀ - algebraMap k A (ε a₀)
  have ha_ker : ε a = 0 := by
    show ε (a₀ - algebraMap k A (ε a₀)) = 0
    rw [map_sub, AlgHom.commutes]; exact sub_self _
  have hχ₁a : d.χ 1 a ≠ 0 := by
    show d.χ 1 (a₀ - algebraMap k A (ε a₀)) ≠ 0
    rwa [map_sub, χ_one_algebraMap_aux d, sub_zero]
  have hli := powers_linearIndependent_aux (d := d) ha_ker hχ₁a
  set N := Module.finrank k A + 1
  have hli_fin : LinearIndependent k ((fun n : ℕ => a ^ n) ∘ (Fin.val : Fin N → ℕ)) :=
    hli.comp Fin.val Fin.val_injective
  have hcard := hli_fin.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  omega


public abbrev TensorCategories.HigherDerivationSystem.χ_one_mul
  {k : Type w} [Field k]
  {A : Type w} [Ring A] [Algebra k A]
  {ε : A →ₐ[k] k}
  {a b : A}
  (hds : HigherDerivationSystem k A ε) :
  hds.χ 1 (a * b) = hds.χ 1 a * ε b + ε a * hds.χ 1 b :=
  main (d := hds)

public abbrev TensorCategories.HigherDerivationSystem.χ_apply_zero
  {k : Type w} [Field k]
  {A : Type w} [Ring A] [Algebra k A]
  {ε : A →ₐ[k] k}
  (hds : HigherDerivationSystem k A ε) (a : A) :
  hds.χ 0 a = ε a :=
  χ_apply_zero_aux (d := hds) a

public abbrev TensorCategories.HigherDerivationSystem.χ_one_one
  {k : Type w} [Field k]
  {A : Type w} [Ring A] [Algebra k A]
  {ε : A →ₐ[k] k}
  (hds : HigherDerivationSystem k A ε) :
  hds.χ 1 1 = 0 :=
  χ_one_one_aux (d := hds)

public abbrev TensorCategories.HigherDerivationSystem.χ_one_algebraMap
  {k : Type w} [Field k]
  {A : Type w} [Ring A] [Algebra k A]
  {ε : A →ₐ[k] k}
  (hds : HigherDerivationSystem k A ε) (r : k) :
  hds.χ 1 (algebraMap k A r) = 0 :=
  χ_one_algebraMap_aux (d := hds) r

public abbrev TensorCategories.HigherDerivationSystem.χ_pow_vanish
  {k : Type w} [Field k]
  {A : Type w} [Ring A] [Algebra k A]
  {ε : A →ₐ[k] k}
  (hds : HigherDerivationSystem k A ε)
  {a : A} (ha : ε a = 0) (m n : ℕ) (hmn : m < n) :
  hds.χ m (a ^ n) = 0 :=
  χ_pow_vanish_aux (m := m) (n := n) (d := hds) ha hmn

public abbrev TensorCategories.HigherDerivationSystem.χ_pow_diagonal
  {k : Type w} [Field k]
  {A : Type w} [Ring A] [Algebra k A]
  {ε : A →ₐ[k] k}
  (hds : HigherDerivationSystem k A ε)
  {a : A} (ha : ε a = 0) (n : ℕ) :
  hds.χ n (a ^ n) = (n.factorial : k) * hds.χ 1 a ^ n :=
  χ_pow_diagonal_aux (d := hds) ha n

public abbrev TensorCategories.HigherDerivationSystem.coeff_zero_of_sum_pow_eq_zero
  {k : Type w} [Field k]
  {A : Type w} [Ring A] [Algebra k A]
  {ε : A →ₐ[k] k} [CharZero k]
  {a : A} {s : Finset ℕ} {g : ℕ → k} {i : ℕ}
  (hds : HigherDerivationSystem k A ε)
  (ha : ε a = 0)
  (hne : hds.χ 1 a ≠ 0)
  (hzero : ∑ j ∈ s, g j • a ^ j = 0)
  (hi : i ∈ s) :
  g i = 0 :=
  coeff_zero_of_sum_pow_eq_zero_aux (d := hds) ha hne hzero hi

public abbrev TensorCategories.HigherDerivationSystem.powers_linearIndependent
  {k : Type w} [Field k]
  {A : Type w} [Ring A] [Algebra k A]
  {ε : A →ₐ[k] k} [CharZero k]
  {a : A}
  (hds : HigherDerivationSystem k A ε)
  (ha : ε a = 0)
  (hne : hds.χ 1 a ≠ 0) :
  LinearIndependent k (fun n : ℕ => a ^ n) :=
  powers_linearIndependent_aux (d := hds) ha hne

public abbrev higher_derivation_vanishes_eq
  {k : Type w} [Field k]
  {A : Type w} [Ring A] [Algebra k A]
  {ε : A →ₐ[k] k} [CharZero k] [FiniteDimensional k A]
  (hds : HigherDerivationSystem k A ε) :
  hds.χ 1 = 0 :=
  higher_derivation_vanishes_eq_aux (d := hds)


-- created on 2026-10-23
-- updated on 2026-12-17
