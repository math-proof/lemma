module
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.FactorialRatio
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[factorialProd_nil](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/FactorialRatio.lean)
-/
@[path]
private lemma main
  {n : ℕ} :
-- imply
  factorialProd [] n = 1 :=
-- proof
  rfl

/--
[factorialProd_cons](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/FactorialRatio.lean)
-/
@[path]
private lemma factorialProd_cons_path
  {a n : ℕ}
  {L : List ℕ} :
-- imply
  factorialProd (a :: L) n =
    Nat.factorial (a * n) * factorialProd L n :=
-- proof
  rfl

/--
[factorialProd_perm](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/FactorialRatio.lean)
-/
@[path]
private lemma factorialProd_perm_path
  {L₁ L₂ : List ℕ}
  {n : ℕ}
-- given
  (h : List.Perm L₁ L₂) :
-- imply
  factorialProd L₁ n = factorialProd L₂ n := by
-- proof
  unfold factorialProd
  exact (h.map _).prod_eq

/--
[factorialProd_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/FactorialRatio.lean)
-/
@[path]
private lemma factorialProd_zero_path
  {L : List ℕ} :
-- imply
  factorialProd L 0 = 1 := by
-- proof
  unfold factorialProd
  apply List.prod_eq_one
  intro x hx
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
  rw [Nat.mul_zero, Nat.factorial_zero]

/--
[factorialProd_dvd_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/FactorialRatio.lean)
-/
@[path]
private lemma factorialProd_dvd_zero_path
  {A B : List ℕ} :
-- imply
  factorialProd B 0 ∣ factorialProd A 0 := by
-- proof
  rw [factorialProd_zero_path, factorialProd_zero_path]

/--
[isIntegralFactorialRatio_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/FactorialRatio.lean)
-/
@[path]
private lemma isIntegralFactorialRatio_iff_path
  {A B : List ℕ} :
-- imply
  IsIntegralFactorialRatio A B ↔
    (∀ a ∈ A, a > 0) ∧ (∀ b ∈ B, b > 0) ∧ A.sum = B.sum ∧
    ∀ n : ℕ, factorialProd B n ∣ factorialProd A n :=
-- proof
  Iff.rfl

/--
[IsIntegralFactorialRatio.pos_left](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/FactorialRatio.lean)
-/
@[path]
private lemma isIntegralFactorialRatio_pos_left_path
  {A B : List ℕ}
-- given
  (h : IsIntegralFactorialRatio A B) :
-- imply
  ∀ a ∈ A, a > 0 :=
-- proof
  h.1

/--
[IsIntegralFactorialRatio.pos_right](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/FactorialRatio.lean)
-/
@[path]
private lemma isIntegralFactorialRatio_pos_right_path
  {A B : List ℕ}
-- given
  (h : IsIntegralFactorialRatio A B) :
-- imply
  ∀ b ∈ B, b > 0 :=
-- proof
  h.2.1

/--
[IsIntegralFactorialRatio.sum_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/FactorialRatio.lean)
-/
@[path]
private lemma isIntegralFactorialRatio_sum_eq_path
  {A B : List ℕ}
-- given
  (h : IsIntegralFactorialRatio A B) :
-- imply
  A.sum = B.sum :=
-- proof
  h.2.2.1

/--
[IsIntegralFactorialRatio.dvd](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/FactorialRatio.lean)
-/
@[path]
private lemma isIntegralFactorialRatio_dvd_path
  {A B : List ℕ}
  {n : ℕ}
-- given
  (h : IsIntegralFactorialRatio A B) :
-- imply
  factorialProd B n ∣ factorialProd A n :=
-- proof
  h.2.2.2 n

/--
[IsIntegralFactorialRatio.mk](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/FactorialRatio.lean)
-/
@[path]
private lemma isIntegralFactorialRatio_mk_path
  {A B : List ℕ}
-- given
  (h_a : ∀ a ∈ A, a > 0)
  (h_b : ∀ b ∈ B, b > 0)
  (h_sum : A.sum = B.sum)
  (h_dvd : ∀ n : ℕ, factorialProd B n ∣ factorialProd A n) :
-- imply
  IsIntegralFactorialRatio A B :=
-- proof
  ⟨h_a, h_b, h_sum, h_dvd⟩

/--
[isIntegralFactorialRatio_perm_left](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/FactorialRatio.lean)
-/
@[path]
private lemma isIntegralFactorialRatio_perm_left_path
  {A A' B : List ℕ}
-- given
  (h_perm : List.Perm A A')
  (h : IsIntegralFactorialRatio A B) :
-- imply
  IsIntegralFactorialRatio A' B := by
-- proof
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  refine ⟨?_, h₂, ?_, ?_⟩
  ·
    intro a ha
    exact h₁ a ((h_perm.symm.mem_iff).mp ha)
  ·
    rwa [← h_perm.sum_eq]
  ·
    intro n
    rw [← factorialProd_perm_path h_perm]
    exact h₄ n

/--
[isIntegralFactorialRatio_perm_right](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/FactorialRatio.lean)
-/
@[path]
private lemma isIntegralFactorialRatio_perm_right_path
  {A B B' : List ℕ}
-- given
  (h_perm : List.Perm B B')
  (h : IsIntegralFactorialRatio A B) :
-- imply
  IsIntegralFactorialRatio A B' := by
-- proof
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  refine ⟨h₁, ?_, ?_, ?_⟩
  ·
    intro b hb
    exact h₂ b ((h_perm.symm.mem_iff).mp hb)
  ·
    rwa [← h_perm.sum_eq]
  ·
    intro n
    rw [← factorialProd_perm_path h_perm]
    exact h₄ n

/--
[isIntegralFactorialRatio_perm](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/FactorialRatio.lean)
-/
@[path]
private lemma isIntegralFactorialRatio_perm_path
  {A A' B B' : List ℕ}
-- given
  (h_left : List.Perm A A')
  (h_right : List.Perm B B')
  (h : IsIntegralFactorialRatio A B) :
-- imply
  IsIntegralFactorialRatio A' B' :=
-- proof
  isIntegralFactorialRatio_perm_right_path h_right
    (isIntegralFactorialRatio_perm_left_path h_left h)

/--
[isIntegralFactorialRatio_refl](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/FactorialRatio.lean)
-/
@[path]
private lemma isIntegralFactorialRatio_refl_path
  {L : List ℕ}
-- given
  (h : ∀ a ∈ L, a > 0) :
-- imply
  IsIntegralFactorialRatio L L :=
-- proof
  ⟨h, h, rfl, fun _ => dvd_rfl⟩

/--
[isIntegralFactorialRatio_singleton_self](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/FactorialRatio.lean)
-/
@[path]
private lemma isIntegralFactorialRatio_singleton_self_path
  {c : ℕ}
-- given
  (h : c > 0) :
-- imply
  IsIntegralFactorialRatio [c] [c] := by
-- proof
  refine ⟨?_, ?_, rfl, fun _ => dvd_rfl⟩
  ·
    intro a ha
    simpa only [List.mem_singleton.mp ha] using h
  ·
    intro b hb
    simpa only [List.mem_singleton.mp hb] using h

/--
[isIntegralFactorialRatio_centralBinom](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/FactorialRatio.lean)
-/
@[path]
private lemma isIntegralFactorialRatio_centralBinom_path :
-- imply
  IsIntegralFactorialRatio [2] [1, 1] := by
-- proof
  refine ⟨?_, ?_, rfl, ?_⟩
  ·
    intro a ha
    rw [List.mem_singleton.mp ha]
    decide
  ·
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hb
    rw [hb]
    decide
  ·
    intro n
    have h := Nat.factorial_mul_factorial_dvd_factorial_add n n
    have h2 : n + n = 2 * n := by omega
    rw [h2] at h
    simpa [factorialProd] using h


public abbrev factorialProd_nil
  {n : ℕ} :
-- imply
  factorialProd [] n = 1 :=
-- proof
  main

public abbrev factorialProd_cons
  {a : ℕ}
  {L : List ℕ}
  {n : ℕ} :
-- imply
  factorialProd (a :: L) n =
    Nat.factorial (a * n) * factorialProd L n :=
-- proof
  factorialProd_cons_path

public abbrev factorialProd_perm
  {L₁ L₂ : List ℕ}
  {n : ℕ}
-- given
  (h : List.Perm L₁ L₂) :
-- imply
  factorialProd L₁ n = factorialProd L₂ n :=
-- proof
  factorialProd_perm_path h

public abbrev factorialProd_zero
  {L : List ℕ} :
-- imply
  factorialProd L 0 = 1 :=
-- proof
  factorialProd_zero_path

public abbrev factorialProd_dvd_zero
  {A B : List ℕ} :
-- imply
  factorialProd B 0 ∣ factorialProd A 0 :=
-- proof
  factorialProd_dvd_zero_path

public abbrev isIntegralFactorialRatio_iff
  {A B : List ℕ} :
-- imply
  IsIntegralFactorialRatio A B ↔
    (∀ a ∈ A, a > 0) ∧ (∀ b ∈ B, b > 0) ∧ A.sum = B.sum ∧
    ∀ n : ℕ, factorialProd B n ∣ factorialProd A n :=
-- proof
  isIntegralFactorialRatio_iff_path

public abbrev IsIntegralFactorialRatio.pos_left
  {A B : List ℕ}
-- given
  (h : IsIntegralFactorialRatio A B) :
-- imply
  ∀ a ∈ A, a > 0 :=
-- proof
  isIntegralFactorialRatio_pos_left_path h

public abbrev IsIntegralFactorialRatio.pos_right
  {A B : List ℕ}
-- given
  (h : IsIntegralFactorialRatio A B) :
-- imply
  ∀ b ∈ B, b > 0 :=
-- proof
  isIntegralFactorialRatio_pos_right_path h

public abbrev IsIntegralFactorialRatio.sum_eq
  {A B : List ℕ}
-- given
  (h : IsIntegralFactorialRatio A B) :
-- imply
  A.sum = B.sum :=
-- proof
  isIntegralFactorialRatio_sum_eq_path h

public abbrev IsIntegralFactorialRatio.dvd
  {A B : List ℕ}
  {n : ℕ}
-- given
  (h : IsIntegralFactorialRatio A B) :
-- imply
  factorialProd B n ∣ factorialProd A n :=
-- proof
  isIntegralFactorialRatio_dvd_path h

public abbrev IsIntegralFactorialRatio.mk
  {A B : List ℕ}
-- given
  (hA : ∀ a ∈ A, a > 0)
  (hB : ∀ b ∈ B, b > 0)
  (hsum : A.sum = B.sum)
  (hdvd : ∀ n : ℕ, factorialProd B n ∣ factorialProd A n) :
-- imply
  IsIntegralFactorialRatio A B :=
-- proof
  isIntegralFactorialRatio_mk_path hA hB hsum hdvd

public abbrev isIntegralFactorialRatio_perm_left
  {A A' B : List ℕ}
-- given
  (hperm : List.Perm A A')
  (h : IsIntegralFactorialRatio A B) :
-- imply
  IsIntegralFactorialRatio A' B :=
-- proof
  isIntegralFactorialRatio_perm_left_path hperm h

public abbrev isIntegralFactorialRatio_perm_right
  {A B B' : List ℕ}
-- given
  (hperm : List.Perm B B')
  (h : IsIntegralFactorialRatio A B) :
-- imply
  IsIntegralFactorialRatio A B' :=
-- proof
  isIntegralFactorialRatio_perm_right_path hperm h

public abbrev isIntegralFactorialRatio_perm
  {A A' B B' : List ℕ}
-- given
  (hA : List.Perm A A')
  (hB : List.Perm B B')
  (h : IsIntegralFactorialRatio A B) :
-- imply
  IsIntegralFactorialRatio A' B' :=
-- proof
  isIntegralFactorialRatio_perm_path hA hB h

public abbrev isIntegralFactorialRatio_refl
  {L : List ℕ}
-- given
  (hpos : ∀ a ∈ L, a > 0) :
-- imply
  IsIntegralFactorialRatio L L :=
-- proof
  isIntegralFactorialRatio_refl_path hpos

public abbrev isIntegralFactorialRatio_singleton_self
  {c : ℕ}
-- given
  (hc : c > 0) :
-- imply
  IsIntegralFactorialRatio [c] [c] :=
-- proof
  isIntegralFactorialRatio_singleton_self_path hc

public abbrev isIntegralFactorialRatio_centralBinom :
-- imply
  IsIntegralFactorialRatio [2] [1, 1] :=
-- proof
  isIntegralFactorialRatio_centralBinom_path


-- created on 2026-10-20
-- updated on 2026-12-17
