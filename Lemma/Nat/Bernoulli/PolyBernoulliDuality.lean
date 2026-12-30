module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.Bernoulli.PolyBernoulliDuality
open scoped BigOperators
open MetaMathlibExt
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[descFactorial_pascal_Q](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Bernoulli/PolyBernoulliDuality.lean)
-/
@[path]
private lemma main (x s : ℕ) :
  (((x + 1).descFactorial (s + 1) : ℕ) : ℚ) =
  (((x.descFactorial (s + 1) : ℕ)) : ℚ) + ((s + 1 : ℕ) : ℚ) * ((((x.descFactorial s : ℕ))) : ℚ) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (x + 1) (s + 1)
  have h1 := Nat.descFactorial_eq_factorial_mul_choose x (s + 1)
  have h2 := Nat.descFactorial_eq_factorial_mul_choose x s
  have hc : (x + 1).choose (s + 1) = x.choose s + x.choose (s + 1) := Nat.choose_succ_succ x s
  have hf : ((s + 1).factorial : ℚ) = ((s + 1 : ℕ) : ℚ) * ((s.factorial : ℕ) : ℚ) := by
    exact_mod_cast Nat.factorial_succ s
  have e1 : ((((x + 1).descFactorial (s + 1) : ℕ)) : ℚ) =
    (((s + 1).factorial : ℕ) : ℚ) * ((((x + 1).choose (s + 1) : ℕ)) : ℚ) := by
    exact_mod_cast congrArg Nat.cast h
  have e2 : ((((x.descFactorial (s + 1) : ℕ))) : ℚ) =
    (((s + 1).factorial : ℕ) : ℚ) * ((((x.choose (s + 1) : ℕ))) : ℚ) := by
    exact_mod_cast congrArg Nat.cast h1
  have e3 : ((((x.descFactorial s : ℕ))) : ℚ) =
    (((s.factorial : ℕ)) : ℚ) * ((((x.choose s : ℕ))) : ℚ) := by
    exact_mod_cast congrArg Nat.cast h2
  rw [e1, e2, e3, hc]
  push_cast
  rw [hf]
  push_cast
  ring


/--
[descFactorial_pascal_Q](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Bernoulli/PolyBernoulliDuality.lean)
-/
public abbrev descFactorial_pascal_Q := @_root_.main

/--
[mul_descFactorial_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Bernoulli/PolyBernoulliDuality.lean)
-/
@[path]
private lemma mul_descFactorial_eq_path (t s : ℕ) :
  (((t + 1 : ℕ)) : ℚ) * ((((t + 1).descFactorial s : ℕ)) : ℚ) =
  ((((t + 1).descFactorial (s + 1) : ℕ)) : ℚ) + (((s : ℕ)) : ℚ) * ((((t + 1).descFactorial s : ℕ)) : ℚ) := by
  by_cases hle : s ≤ t + 1
  · have hdf := Nat.descFactorial_succ (t + 1) s
    have hsub : ((((t + 1 - s : ℕ)))) = (((t + 1 : ℕ)) : ℚ) - (((s : ℕ)) : ℚ) := Nat.cast_sub hle
    have e : ((((t + 1).descFactorial (s + 1) : ℕ)) : ℚ) =
      ((((t + 1 - s : ℕ)))) * ((((t + 1).descFactorial s : ℕ)) : ℚ) := by
      exact_mod_cast congrArg Nat.cast hdf
    rw [e, hsub]
    ring
  · have hlt : t + 1 < s := Nat.lt_of_not_ge hle
    have hz1 : (t + 1).descFactorial s = 0 := Nat.descFactorial_of_lt hlt
    have hle2 : t + 1 < s + 1 := by omega
    have hz2 : (t + 1).descFactorial (s + 1) = 0 := Nat.descFactorial_of_lt hle2
    rw [hz1, hz2]
    simp


/--
[mul_descFactorial_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Bernoulli/PolyBernoulliDuality.lean)
-/
public abbrev mul_descFactorial_eq := @_root_.mul_descFactorial_eq_path

/--
[hA1B](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Bernoulli/PolyBernoulliDuality.lean)
-/
@[path]
private lemma hA1B_path (m s : ℕ) :
  (∑ r ∈ Finset.range (m + 1 + 1),
    (-1 : ℚ) ^ r * ((((r + 1).factorial : ℕ)) : ℚ) *
      ((Nat.stirlingSecond (m + 1) r : ℕ) : ℚ) *
      ((((r + 1).descFactorial (s + 1) : ℕ)) : ℚ)) +
    (∑ t ∈ Finset.range (m + 1 + 1),
      (-1 : ℚ) ^ (t + 1) * ((((t + 1).factorial : ℕ)) : ℚ) *
        ((Nat.stirlingSecond (m + 1) t : ℕ) : ℚ) *
        ((((t + 1 + 1).descFactorial (s + 1) : ℕ)) : ℚ)) =
    -((s + 1 : ℕ) : ℚ) *
      (∑ t ∈ Finset.range (m + 1 + 1),
        (-1 : ℚ) ^ t * ((((t + 1).factorial : ℕ)) : ℚ) *
          ((Nat.stirlingSecond (m + 1) t : ℕ) : ℚ) *
          ((((t + 1).descFactorial s : ℕ)) : ℚ)) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  have hP := main (r + 1) s
  have hsign : (-1 : ℚ) ^ (r + 1) = -(-1 : ℚ) ^ r := by
    rw [pow_succ]; ring
  rw [hsign]
  linear_combination -((-1 : ℚ) ^ r * ((((r + 1).factorial : ℕ)) : ℚ) *
    ((Nat.stirlingSecond (m + 1) r : ℕ) : ℚ)) * hP


/--
[hA1B](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Bernoulli/PolyBernoulliDuality.lean)
-/
public abbrev hA1B := @_root_.hA1B_path

/--
[hM](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Bernoulli/PolyBernoulliDuality.lean)
-/
@[path]
private lemma hM_path (m s : ℕ) :
  (∑ t ∈ Finset.range (m + 1 + 1),
    (-1 : ℚ) ^ t * ((((t + 1).factorial : ℕ)) : ℚ) *
      ((Nat.stirlingSecond (m + 1) t : ℕ) : ℚ) *
      ((((t + 1).descFactorial s : ℕ)) : ℚ)) =
    Hsum (m + 1) (s + 1) + ((s : ℕ) : ℚ) * Hsum (m + 1) s := by
  unfold Hsum
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  have hB := mul_descFactorial_eq_path r s
  have hf : ((((r + 1).factorial : ℕ)) : ℚ) =
    (((r + 1 : ℕ)) : ℚ) * ((((r).factorial : ℕ)) : ℚ) := by
    exact_mod_cast Nat.factorial_succ r
  rw [hf]
  linear_combination (-1 : ℚ) ^ r * ((Nat.stirlingSecond (m + 1) r : ℕ) : ℚ) *
    ((r.factorial : ℕ) : ℚ) * hB


/--
[hM](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Bernoulli/PolyBernoulliDuality.lean)
-/
public abbrev hM := @_root_.hM_path

/--
[hzS'](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Bernoulli/PolyBernoulliDuality.lean)
-/
@[path]
private lemma hzS'_path (m : ℕ) : Nat.stirlingSecond (m + 1) (m + 1 + 1) = 0 :=
  Nat.stirlingSecond_eq_zero_of_lt (by omega)


/--
[hzS'](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Bernoulli/PolyBernoulliDuality.lean)
-/
public abbrev hzS' := @_root_.hzS'_path

/--
[hHrfl](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Bernoulli/PolyBernoulliDuality.lean)
-/
@[path]
private lemma hHrfl_path (m s : ℕ) : Hsum (m + 1) (s + 1) =
  (∑ r ∈ Finset.range (m + 1 + 1),
    (-1 : ℚ) ^ r * ((r.factorial : ℕ) : ℚ) *
      ((Nat.stirlingSecond (m + 1) r : ℕ) : ℚ) *
      ((((r + 1).descFactorial (s + 1) : ℕ)) : ℚ)) := by
  rfl


/--
[hHrfl](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Bernoulli/PolyBernoulliDuality.lean)
-/
public abbrev hHrfl := @_root_.hHrfl_path

/--
[stirling_split_unif](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Bernoulli/PolyBernoulliDuality.lean)
-/
@[path]
private lemma stirling_split_unif_path (m r : ℕ) :
  Nat.stirlingSecond (m + 1 + 1) r =
  r * Nat.stirlingSecond (m + 1) r + Nat.stirlingSecond (m + 1) (r - 1) := by
  cases r with
  | zero =>
    simp [Nat.stirlingSecond_succ_zero, Nat.stirlingSecond_succ_zero]
  | succ k =>
    simp only [Nat.add_sub_cancel]
    exact Nat.stirlingSecond_succ_succ (m + 1) k


/--
[stirling_split_unif](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Bernoulli/PolyBernoulliDuality.lean)
-/
public abbrev stirling_split_unif := @_root_.stirling_split_unif_path

/--
[Bshift](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Bernoulli/PolyBernoulliDuality.lean)
-/
@[path]
private lemma Bshift_path (m s : ℕ) :
  (∑ r ∈ Finset.range (m + 1 + 1 + 1),
    (-1 : ℚ) ^ r * ((r.factorial : ℕ) : ℚ) * ((Nat.stirlingSecond (m + 1) (r - 1) : ℕ) : ℚ) *
      ((((r + 1).descFactorial (s + 1) : ℕ)) : ℚ)) =
  ∑ t ∈ Finset.range (m + 1 + 1),
    (-1 : ℚ) ^ (t + 1) * ((((t + 1).factorial : ℕ)) : ℚ) * ((Nat.stirlingSecond (m + 1) t : ℕ) : ℚ) *
      ((((t + 1 + 1).descFactorial (s + 1) : ℕ)) : ℚ) := by
  rw [Finset.sum_range_succ']
  have h0 : (-1 : ℚ) ^ 0 * ((Nat.factorial 0 : ℕ) : ℚ) * ((Nat.stirlingSecond (m + 1) (0 - 1) : ℕ) : ℚ) *
    ((((0 + 1).descFactorial (s + 1) : ℕ)) : ℚ) = 0 := by
    simp only [Nat.zero_sub]
    simp [Nat.stirlingSecond_succ_zero]
  rw [h0, add_zero]
  apply Finset.sum_congr rfl
  intro t ht
  simp only [Nat.add_sub_cancel]


/--
[Bshift](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Bernoulli/PolyBernoulliDuality.lean)
-/
public abbrev Bshift := @_root_.Bshift_path

/--
[hAfull](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Bernoulli/PolyBernoulliDuality.lean)
-/
@[path]
private lemma hAfull_path (m s : ℕ) :
  (∑ r ∈ Finset.range (m + 1 + 1 + 1),
    (-1 : ℚ) ^ r * (((r : ℕ)) : ℚ) * ((r.factorial : ℕ) : ℚ) *
      ((Nat.stirlingSecond (m + 1) r : ℕ) : ℚ) *
      ((((r + 1).descFactorial (s + 1) : ℕ)) : ℚ)) =
  (∑ r ∈ Finset.range (m + 1 + 1 + 1),
    (-1 : ℚ) ^ r * ((((r + 1).factorial : ℕ)) : ℚ) *
      ((Nat.stirlingSecond (m + 1) r : ℕ) : ℚ) *
      ((((r + 1).descFactorial (s + 1) : ℕ)) : ℚ)) -
  (∑ r ∈ Finset.range (m + 1 + 1 + 1),
    (-1 : ℚ) ^ r * ((r.factorial : ℕ) : ℚ) *
      ((Nat.stirlingSecond (m + 1) r : ℕ) : ℚ) *
      ((((r + 1).descFactorial (s + 1) : ℕ)) : ℚ)) := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  have hf : ((((r + 1).factorial : ℕ)) : ℚ) =
    (((r + 1 : ℕ)) : ℚ) * ((((r).factorial : ℕ)) : ℚ) := by
    exact_mod_cast Nat.factorial_succ r
  have hc : ((((r : ℕ))) : ℚ) = (((r + 1 : ℕ)) : ℚ) - 1 := by
    push_cast; ring
  rw [hf, hc]
  ring


/--
[hAfull](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Bernoulli/PolyBernoulliDuality.lean)
-/
public abbrev hAfull := @_root_.hAfull_path

/--
[hA1red](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Bernoulli/PolyBernoulliDuality.lean)
-/
@[path]
private lemma hA1red_path (m s : ℕ) :
  (∑ r ∈ Finset.range (m + 1 + 1 + 1),
    (-1 : ℚ) ^ r * ((((r + 1).factorial : ℕ)) : ℚ) *
      ((Nat.stirlingSecond (m + 1) r : ℕ) : ℚ) *
      ((((r + 1).descFactorial (s + 1) : ℕ)) : ℚ)) =
  (∑ r ∈ Finset.range (m + 1 + 1),
    (-1 : ℚ) ^ r * ((((r + 1).factorial : ℕ)) : ℚ) *
      ((Nat.stirlingSecond (m + 1) r : ℕ) : ℚ) *
      ((((r + 1).descFactorial (s + 1) : ℕ)) : ℚ)) := by
  have htop : (-1 : ℚ) ^ (m + 1 + 1) * (((((m + 1 + 1) + 1).factorial : ℕ)) : ℚ) *
    ((Nat.stirlingSecond (m + 1) (m + 1 + 1) : ℕ) : ℚ) *
    ((((((m + 1 + 1) + 1)).descFactorial (s + 1) : ℕ)) : ℚ) = 0 := by
    rw [hzS'_path m]; simp
  have h := Finset.sum_range_succ (fun r =>
    (-1 : ℚ) ^ r * ((((r + 1).factorial : ℕ)) : ℚ) *
      ((Nat.stirlingSecond (m + 1) r : ℕ) : ℚ) *
      ((((r + 1).descFactorial (s + 1) : ℕ)) : ℚ)) (m + 1 + 1)
  rw [h, htop, add_zero]


/--
[hA1red](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Bernoulli/PolyBernoulliDuality.lean)
-/
public abbrev hA1red := @_root_.hA1red_path

/--
[hA2redExp](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Bernoulli/PolyBernoulliDuality.lean)
-/
@[path]
private lemma hA2redExp_path (m s : ℕ) :
  (∑ r ∈ Finset.range (m + 1 + 1 + 1),
    (-1 : ℚ) ^ r * ((r.factorial : ℕ) : ℚ) *
      ((Nat.stirlingSecond (m + 1) r : ℕ) : ℚ) *
      ((((r + 1).descFactorial (s + 1) : ℕ)) : ℚ)) =
  (∑ r ∈ Finset.range (m + 1 + 1),
    (-1 : ℚ) ^ r * ((r.factorial : ℕ) : ℚ) *
      ((Nat.stirlingSecond (m + 1) r : ℕ) : ℚ) *
      ((((r + 1).descFactorial (s + 1) : ℕ)) : ℚ)) := by
  have htop : (-1 : ℚ) ^ (m + 1 + 1) * ((((m + 1 + 1).factorial : ℕ)) : ℚ) *
    ((Nat.stirlingSecond (m + 1) (m + 1 + 1) : ℕ) : ℚ) *
    (((((m + 1 + 1) + 1).descFactorial (s + 1) : ℕ)) : ℚ) = 0 := by
    rw [hzS'_path m]; simp
  have h := Finset.sum_range_succ (fun r =>
    (-1 : ℚ) ^ r * ((r.factorial : ℕ) : ℚ) *
      ((Nat.stirlingSecond (m + 1) r : ℕ) : ℚ) *
      ((((r + 1).descFactorial (s + 1) : ℕ)) : ℚ)) (m + 1 + 1)
  rw [h, htop, add_zero]


/--
[hA2redExp](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Bernoulli/PolyBernoulliDuality.lean)
-/
public abbrev hA2redExp := @_root_.hA2redExp_path

/--
[Hsum_succ_succ_aux](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Bernoulli/PolyBernoulliDuality.lean)
-/
@[path]
private lemma Hsum_succ_succ_aux_path (m s : ℕ) :
  Hsum (m + 1 + 1) (s + 1) =
  -((s + 2 : ℕ) : ℚ) * Hsum (m + 1) (s + 1) -
    ((s + 1 : ℕ) : ℚ) * (((s : ℕ)) : ℚ) * Hsum (m + 1) s := by
  have hAB : Hsum (m + 1 + 1) (s + 1) =
    (∑ r ∈ Finset.range (m + 1 + 1 + 1),
      (-1 : ℚ) ^ r * (((r : ℕ)) : ℚ) * ((r.factorial : ℕ) : ℚ) *
        ((Nat.stirlingSecond (m + 1) r : ℕ) : ℚ) *
        ((((r + 1).descFactorial (s + 1) : ℕ)) : ℚ)) +
    (∑ r ∈ Finset.range (m + 1 + 1 + 1),
      (-1 : ℚ) ^ r * ((r.factorial : ℕ) : ℚ) * ((Nat.stirlingSecond (m + 1) (r - 1) : ℕ) : ℚ) *
        ((((r + 1).descFactorial (s + 1) : ℕ)) : ℚ)) := by
    unfold Hsum
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r hr
    have hS := stirling_split_unif_path m r
    have c : ((Nat.stirlingSecond (m + 1 + 1) r : ℕ) : ℚ) =
      (((r : ℕ)) : ℚ) * ((Nat.stirlingSecond (m + 1) r : ℕ) : ℚ) +
        ((Nat.stirlingSecond (m + 1) (r - 1) : ℕ) : ℚ) := by
      exact_mod_cast hS
    rw [c]
    ring
  rw [hAB, hAfull_path, hA1red_path, hA2redExp_path, ← hHrfl_path, Bshift_path, sub_add_eq_add_sub, hA1B_path, hM_path]
  push_cast
  ring


/--
[Hsum_succ_succ_aux](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Bernoulli/PolyBernoulliDuality.lean)
-/
public abbrev Hsum_succ_succ_aux := @_root_.Hsum_succ_succ_aux_path

/--
[Hsum_one_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Bernoulli/PolyBernoulliDuality.lean)
-/
@[path]
private lemma Hsum_one_zero_path : Hsum 1 0 = -Hsum 0 0 := by
  unfold Hsum
  simp [Finset.sum_range_succ, Nat.stirlingSecond_succ_zero, Nat.stirlingSecond_self]


/--
[Hsum_one_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Bernoulli/PolyBernoulliDuality.lean)
-/
public abbrev Hsum_one_zero := @_root_.Hsum_one_zero_path

/--
[Qshift_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Bernoulli/PolyBernoulliDuality.lean)
-/
@[path]
private lemma Qshift_zero_path (m : ℕ) :
  (∑ k ∈ Finset.range (m + 1 + 1),
    (-1 : ℚ) ^ (k + 1) * (((k + 1).factorial : ℕ) : ℚ) *
      ((Nat.stirlingSecond (m + 1) k : ℕ) : ℚ)) =
  ∑ k ∈ Finset.range (m + 1),
    (-1 : ℚ) ^ k * (((k + 2).factorial : ℕ) : ℚ) *
      ((Nat.stirlingSecond (m + 1) (k + 1) : ℕ) : ℚ) := by
  rw [Finset.sum_range_succ']
  have h0 : (-1 : ℚ) ^ (0 + 1) * (((0 + 1).factorial : ℕ) : ℚ) *
    ((Nat.stirlingSecond (m + 1) 0 : ℕ) : ℚ) = 0 := by
    simp [Nat.stirlingSecond_succ_zero]
  rw [h0, add_zero]
  apply Finset.sum_congr rfl
  intro k hk
  have hpow : (-1 : ℚ) ^ (k + 1 + 1) = (-1 : ℚ) ^ k := by
    rw [show k + 1 + 1 = k + 2 from rfl]
    simp [pow_add]
  rw [hpow]


/--
[Qshift_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Bernoulli/PolyBernoulliDuality.lean)
-/
public abbrev Qshift_zero := @_root_.Qshift_zero_path

/--
[Hsum_succ_zero_aux](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Bernoulli/PolyBernoulliDuality.lean)
-/
@[path]
private lemma Hsum_succ_zero_aux_path (m : ℕ) : Hsum (m + 1 + 1) 0 = -Hsum (m + 1) 0 := by
  have hL : Hsum (m + 1 + 1) 0 =
    (∑ k ∈ Finset.range (m + 1 + 1),
      (-1 : ℚ) ^ (k + 1) * (((k + 1).factorial : ℕ) : ℚ) *
        ((((k + 1 : ℕ)) : ℚ) * ((Nat.stirlingSecond (m + 1) (k + 1) : ℕ) : ℚ))) +
    (∑ k ∈ Finset.range (m + 1 + 1),
      (-1 : ℚ) ^ (k + 1) * (((k + 1).factorial : ℕ) : ℚ) *
        ((Nat.stirlingSecond (m + 1) k : ℕ) : ℚ)) := by
    unfold Hsum
    simp only [Nat.descFactorial_zero, Nat.cast_one, mul_one]
    rw [Finset.sum_range_succ']
    have h0 : (-1 : ℚ) ^ 0 * ((Nat.factorial 0 : ℕ) : ℚ) *
      ((Nat.stirlingSecond (m + 1 + 1) 0 : ℕ) : ℚ) = 0 := by
      simp [Nat.stirlingSecond_succ_zero]
    rw [h0, add_zero]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    have hS := Nat.stirlingSecond_succ_succ (m + 1) k
    have c : ((Nat.stirlingSecond (m + 1 + 1) (k + 1) : ℕ) : ℚ) =
      (((k + 1 : ℕ)) : ℚ) * ((Nat.stirlingSecond (m + 1) (k + 1) : ℕ) : ℚ) +
        ((Nat.stirlingSecond (m + 1) k : ℕ) : ℚ) := by
      exact_mod_cast hS
    rw [c, mul_add]
  have hR : Hsum (m + 1) 0 =
    ∑ k ∈ Finset.range (m + 1),
      (-1 : ℚ) ^ (k + 1) * (((k + 1).factorial : ℕ) : ℚ) *
        ((Nat.stirlingSecond (m + 1) (k + 1) : ℕ) : ℚ) := by
    unfold Hsum
    simp only [Nat.descFactorial_zero, Nat.cast_one, mul_one]
    rw [Finset.sum_range_succ']
    have h0 : (-1 : ℚ) ^ 0 * ((Nat.factorial 0 : ℕ) : ℚ) *
      ((Nat.stirlingSecond (m + 1) 0 : ℕ) : ℚ) = 0 := by
      simp [Nat.stirlingSecond_succ_zero]
    rw [h0, add_zero]
  rw [hL, hR, Qshift_zero_path]
  have hPtop : (-1 : ℚ) ^ (m + 1 + 1) * ((((m + 1 + 1).factorial : ℕ)) : ℚ) *
    ((((m + 1 + 1 : ℕ)) : ℚ) * ((Nat.stirlingSecond (m + 1) (m + 1 + 1) : ℕ) : ℚ)) = 0 := by
    have hz : Nat.stirlingSecond (m + 1) (m + 1 + 1) = 0 :=
      Nat.stirlingSecond_eq_zero_of_lt (by omega)
    rw [hz]
    simp
  rw [Finset.sum_range_succ (fun k =>
    (-1 : ℚ) ^ (k + 1) * (((k + 1).factorial : ℕ) : ℚ) *
      ((((k + 1 : ℕ)) : ℚ) * ((Nat.stirlingSecond (m + 1) (k + 1) : ℕ) : ℚ)))]
  rw [hPtop, add_zero]
  rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  have hf : ((((k + 2).factorial : ℕ)) : ℚ) =
    (((k + 2 : ℕ)) : ℚ) * ((((k + 1).factorial : ℕ)) : ℚ) := by
    exact_mod_cast Nat.factorial_succ (k + 1)
  have hsign : (-1 : ℚ) ^ (k + 1) = -(-1 : ℚ) ^ k := by
    rw [pow_succ]
    ring
  rw [hf, hsign]
  push_cast
  ring


/--
[Hsum_succ_zero_aux](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Bernoulli/PolyBernoulliDuality.lean)
-/
public abbrev Hsum_succ_zero_aux := @_root_.Hsum_succ_zero_aux_path

/--
[Hsum_succ_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Bernoulli/PolyBernoulliDuality.lean)
-/
@[path]
private lemma Hsum_succ_zero_path (n : ℕ) : Hsum (n + 1) 0 = -Hsum n 0 := by
  cases n with
  | zero => exact Hsum_one_zero_path
  | succ m => exact Hsum_succ_zero_aux_path m


/--
[Hsum_succ_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Bernoulli/PolyBernoulliDuality.lean)
-/
public abbrev Hsum_succ_zero := @_root_.Hsum_succ_zero_path

/--
[Hsum_one_succ](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Bernoulli/PolyBernoulliDuality.lean)
-/
@[path]
private lemma Hsum_one_succ_path (s : ℕ) :
  Hsum 1 (s + 1) = -((s + 2 : ℕ) : ℚ) * Hsum 0 (s + 1) - ((s + 1 : ℕ) : ℚ) * ((s : ℕ) : ℚ) * Hsum 0 s := by
  unfold Hsum
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [Nat.stirlingSecond_succ_zero, Nat.cast_zero, zero_mul, mul_zero, add_zero,
    Nat.stirlingSecond_self, Nat.cast_one, mul_one]
  cases s with
  | zero =>
    have hA : (1 + 1 : ℕ).descFactorial (0 + 1) = 2 := by decide
    have hB : (0 + 1 : ℕ).descFactorial (0 + 1) = 1 := by decide
    have hC : (0 + 1 : ℕ).descFactorial 0 = 1 := by decide
    rw [hA, hB, hC]
    norm_num
  | succ k =>
    have e2 : (1 : ℕ).descFactorial (k + 1 + 1) = 0 := Nat.descFactorial_of_lt (by omega)
    rw [e2]
    simp only [Nat.cast_zero, mul_zero, add_zero]
    cases k with
    | zero =>
      have hA : (1 + 1 : ℕ).descFactorial (0 + 1 + 1) = 2 := by decide
      have hB : (0 + 1 : ℕ).descFactorial (0 + 1) = 1 := by decide
      rw [hA, hB]
      norm_num
    | succ j =>
      have f2 : (1 + 1 : ℕ).descFactorial (j + 1 + 1 + 1) = 0 :=
        Nat.descFactorial_of_lt (by omega)
      have f3 : (0 + 1 : ℕ).descFactorial (j + 1 + 1) = 0 :=
        Nat.descFactorial_of_lt (by omega)
      rw [f2, f3]
      simp


/--
[Hsum_one_succ](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Bernoulli/PolyBernoulliDuality.lean)
-/
public abbrev Hsum_one_succ := @_root_.Hsum_one_succ_path

/--
[Dsum_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Bernoulli/PolyBernoulliDuality.lean)
-/
@[path]
private lemma Dsum_zero_path (n : ℕ) : Dsum n 0 = 1 := by
  unfold Dsum
  simp only [Nat.zero_sub, Nat.factorial_zero, Nat.cast_one, one_mul,
    Nat.stirlingSecond_succ_zero, Nat.cast_zero, zero_add,
    Nat.stirlingSecond_one_right, Nat.cast_one, one_mul, one_pow, mul_one]


/--
[Dsum_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Bernoulli/PolyBernoulliDuality.lean)
-/
public abbrev Dsum_zero := @_root_.Dsum_zero_path

/--
[Dsum_succ](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Bernoulli/PolyBernoulliDuality.lean)
-/
@[path]
private lemma Dsum_succ_path (n s : ℕ) :
  Dsum (n + 1) (s + 1) =
  ((s + 2 : ℕ) : ℚ) * Dsum n (s + 1) + ((s + 1 : ℕ) : ℚ) * ((s : ℕ) : ℚ) * Dsum n s := by
  cases s with
  | zero =>
    rw [Dsum_zero_path]
    have hS := Nat.stirlingSecond_succ_succ (n + 1) 1
    norm_num at hS
    have h1 := Nat.stirlingSecond_one_right (n + 1)
    have h2 := Nat.stirlingSecond_one_right n
    unfold Dsum
    norm_num
    have c : ((Nat.stirlingSecond (n + 1 + 1) 2 : ℕ) : ℚ) =
      2 * ((Nat.stirlingSecond (n + 1) 2 : ℕ) : ℚ) + 1 := by
      have hS' : Nat.stirlingSecond (n + 1 + 1) 2 =
        2 * Nat.stirlingSecond (n + 1) 2 + Nat.stirlingSecond (n + 1) 1 := hS
      rw [hS']
      norm_num [h2]
    have e1 : ((Nat.stirlingSecond (n + 1 + 1) 1 : ℕ) : ℚ) = 1 := by exact_mod_cast h1
    have e2 : ((Nat.stirlingSecond (n + 1) 1 : ℕ) : ℚ) = 1 := by exact_mod_cast h2
    rw [e1, e2, c]
    ring
  | succ k =>
    have hS1 : Nat.stirlingSecond ((n + 1) + 1) (k + 1 + 1) =
      (k + 1 + 1) * Nat.stirlingSecond (n + 1) (k + 1 + 1) + Nat.stirlingSecond (n + 1) (k + 1) :=
      Nat.stirlingSecond_succ_succ (n + 1) (k + 1)
    have hS2 : Nat.stirlingSecond ((n + 1) + 1) ((k + 1 + 1) + 1) =
      ((k + 1 + 1) + 1) * Nat.stirlingSecond (n + 1) ((k + 1 + 1) + 1) +
      Nat.stirlingSecond (n + 1) (k + 1 + 1) :=
      Nat.stirlingSecond_succ_succ (n + 1) (k + 1 + 1)
    have c1 : ((Nat.stirlingSecond ((n + 1) + 1) (k + 1 + 1) : ℕ) : ℚ) =
      ((k + 1 + 1 : ℕ) : ℚ) * ((Nat.stirlingSecond (n + 1) (k + 1 + 1) : ℕ) : ℚ) +
      ((Nat.stirlingSecond (n + 1) (k + 1) : ℕ) : ℚ) := by
      exact_mod_cast hS1
    have c2 : ((Nat.stirlingSecond ((n + 1) + 1) ((k + 1 + 1) + 1) : ℕ) : ℚ) =
      ((((k + 1 + 1) + 1 : ℕ)) : ℚ) * ((Nat.stirlingSecond (n + 1) ((k + 1 + 1) + 1) : ℕ) : ℚ) +
      ((Nat.stirlingSecond (n + 1) (k + 1 + 1) : ℕ) : ℚ) := by
      exact_mod_cast hS2
    have hf1 : ((((k + 1 + 1).factorial : ℕ)) : ℚ) =
      (((k + 1 + 1 : ℕ)) : ℚ) * ((((k + 1).factorial : ℕ)) : ℚ) := by
      exact_mod_cast Nat.factorial_succ (k + 1)
    have hf2 : ((((k + 1).factorial : ℕ)) : ℚ) =
      (((k + 1 : ℕ)) : ℚ) * ((((k).factorial : ℕ)) : ℚ) := by
      exact_mod_cast Nat.factorial_succ k
    unfold Dsum
    simp only [Nat.add_sub_cancel]
    rw [c1, c2, hf1, hf2]
    push_cast
    ring


/--
[Dsum_succ](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Bernoulli/PolyBernoulliDuality.lean)
-/
public abbrev Dsum_succ := @_root_.Dsum_succ_path

/--
[Hsum_succ_succ](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Bernoulli/PolyBernoulliDuality.lean)
-/
@[path]
private lemma Hsum_succ_succ_path (n s : ℕ) :
  Hsum (n + 1) (s + 1) =
  -((s + 2 : ℕ) : ℚ) * Hsum n (s + 1) -
    ((s + 1 : ℕ) : ℚ) * (((s : ℕ)) : ℚ) * Hsum n s := by
  cases n with
  | zero => exact Hsum_one_succ_path s
  | succ m => exact Hsum_succ_succ_aux_path m s


/--
[Hsum_succ_succ](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Bernoulli/PolyBernoulliDuality.lean)
-/
public abbrev Hsum_succ_succ := @_root_.Hsum_succ_succ_path

/--
[Hbase](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Bernoulli/PolyBernoulliDuality.lean)
-/
@[path]
private lemma Hbase_path (s : ℕ) : Hsum 0 s = Dsum 0 s := by
  unfold Hsum Dsum
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [Nat.stirlingSecond_zero, Nat.cast_one, one_mul, mul_one,
    Nat.factorial_zero, pow_zero]
  cases s with
  | zero =>
    simp [Nat.stirlingSecond_self, Nat.stirlingSecond_succ_zero]
  | succ k =>
    cases k with
    | zero =>
      have hz : Nat.stirlingSecond 1 2 = 0 :=
        Nat.stirlingSecond_eq_zero_of_lt (by omega)
      simp only [hz, Nat.cast_zero, mul_zero, add_zero]
      simp [Nat.stirlingSecond_self]
    | succ j =>
      have h1 : Nat.stirlingSecond 1 (j + 1 + 1) = 0 :=
        Nat.stirlingSecond_eq_zero_of_lt (by omega)
      have h2 : Nat.stirlingSecond 1 ((j + 1 + 1) + 1) = 0 :=
        Nat.stirlingSecond_eq_zero_of_lt (by omega)
      have h3 : (1 : ℕ).descFactorial (j + 1 + 1) = 0 :=
        Nat.descFactorial_of_lt (by omega)
      rw [h1, h2, h3]
      simp


/--
[Hbase](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Bernoulli/PolyBernoulliDuality.lean)
-/
public abbrev Hbase := @_root_.Hbase_path

/--
[keyCoeff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Bernoulli/PolyBernoulliDuality.lean)
-/
@[path]
private lemma keyCoeff_path : ∀ (n s : ℕ), Hsum n s = (-1 : ℚ) ^ n * Dsum n s := by
  intro n
  induction n with
  | zero =>
    intro s
    simp only [pow_zero, one_mul]
    exact Hbase_path s
  | succ n ih =>
    intro s
    cases s with
    | zero =>
      rw [Hsum_succ_zero_path, Dsum_zero_path, ih 0, Dsum_zero_path, pow_succ]
      ring
    | succ s =>
      rw [Hsum_succ_succ_path, Dsum_succ_path, ih (s + 1), ih s, pow_succ]
      push_cast
      ring


/--
[keyCoeff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Bernoulli/PolyBernoulliDuality.lean)
-/
public abbrev keyCoeff := @_root_.keyCoeff_path

/--
[neg_one_pow_mul_self](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Bernoulli/PolyBernoulliDuality.lean)
-/
@[path]
private lemma neg_one_pow_mul_self_path (n : ℕ) : (-1 : ℚ) ^ n * (-1 : ℚ) ^ n = 1 := by
  obtain h | h := Nat.even_or_odd n
  · rw [Even.neg_one_pow h]; norm_num
  · rw [Odd.neg_one_pow h]; norm_num


/--
[neg_one_pow_mul_self](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Bernoulli/PolyBernoulliDuality.lean)
-/
public abbrev neg_one_pow_mul_self := @_root_.neg_one_pow_mul_self_path

/--
[F_eq_T](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Bernoulli/PolyBernoulliDuality.lean)
-/
@[path]
private lemma F_eq_T_path (n k : ℕ) : Fsum n k = Tsum n k := by
  have hexpand : ∀ r : ℕ, ((((r + 1) ^ k : ℕ)) : ℚ) =
    ∑ s ∈ Finset.range (k + 1),
      ((Nat.stirlingSecond k s : ℕ) : ℚ) * ((((r + 1).descFactorial s : ℕ)) : ℚ) := by
    intro r
    have h := Nat.pow_eq_sum_stirlingSecond_mul_descFactorial (r + 1) k
    have c : ((((r + 1) ^ k : ℕ)) : ℚ) =
      ((((∑ j ∈ Finset.range (k + 1),
        Nat.stirlingSecond k j * (r + 1).descFactorial j : ℕ))) : ℚ) := by
      exact_mod_cast congrArg Nat.cast h
    rw [c, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro s hs
    simp [Nat.cast_mul]
  have hinner : ∀ s ∈ Finset.range (k + 1),
    (-1 : ℚ) ^ n *
      (∑ r ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ r * (Nat.factorial r : ℚ) * (Nat.stirlingSecond n r : ℚ) *
          (((Nat.stirlingSecond k s : ℕ) : ℚ) * ((((r + 1).descFactorial s : ℕ)) : ℚ))) =
    ((Nat.stirlingSecond k s : ℕ) : ℚ) * Dsum n s := by
    intro s hs
    have hfac : (∑ r ∈ Finset.range (n + 1),
      (-1 : ℚ) ^ r * (Nat.factorial r : ℚ) * (Nat.stirlingSecond n r : ℚ) *
        (((Nat.stirlingSecond k s : ℕ) : ℚ) * ((((r + 1).descFactorial s : ℕ)) : ℚ))) =
      ((Nat.stirlingSecond k s : ℕ) : ℚ) * Hsum n s := by
      unfold Hsum
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      ring
    rw [hfac, keyCoeff_path n s]
    have h2 := neg_one_pow_mul_self_path n
    linear_combination ((Nat.stirlingSecond k s : ℕ) : ℚ) * Dsum n s * h2
  unfold Fsum Tsum
  simp only [hexpand]
  have step1 : (∑ r ∈ Finset.range (n + 1),
    (-1 : ℚ) ^ r * (Nat.factorial r : ℚ) * (Nat.stirlingSecond n r : ℚ) *
      (∑ s ∈ Finset.range (k + 1),
        ((Nat.stirlingSecond k s : ℕ) : ℚ) * ((((r + 1).descFactorial s : ℕ)) : ℚ))) =
    (∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (k + 1),
      (-1 : ℚ) ^ r * (Nat.factorial r : ℚ) * (Nat.stirlingSecond n r : ℚ) *
        (((Nat.stirlingSecond k s : ℕ) : ℚ) * ((((r + 1).descFactorial s : ℕ)) : ℚ))) := by
    apply Finset.sum_congr rfl
    intro r hr
    exact Finset.mul_sum _ _ _
  rw [step1, Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl hinner


/--
[F_eq_T](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Bernoulli/PolyBernoulliDuality.lean)
-/
public abbrev F_eq_T := @_root_.F_eq_T_path

/--
[Gshift](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Bernoulli/PolyBernoulliDuality.lean)
-/
@[path]
private lemma Gshift_path (n k : ℕ) :
  (∑ m ∈ Finset.range (k + 1),
    (((m.factorial : ℕ)) : ℚ) ^ 2 * ((Nat.stirlingSecond (n + 1) (m + 1) : ℕ) : ℚ) *
      ((((m + 1 : ℕ))) : ℚ) * ((Nat.stirlingSecond k (m + 1) : ℕ) : ℚ)) =
  ∑ s ∈ Finset.range (k + 1),
    ((Nat.stirlingSecond k s : ℕ) : ℚ) * (((s : ℕ)) : ℚ) *
      ((((s - 1).factorial : ℕ)) : ℚ) ^ 2 * ((Nat.stirlingSecond (n + 1) s : ℕ) : ℚ) := by
  have hF0 : ((Nat.stirlingSecond k 0 : ℕ) : ℚ) * (((0 : ℕ)) : ℚ) *
    ((((0 - 1).factorial : ℕ)) : ℚ) ^ 2 * ((Nat.stirlingSecond (n + 1) 0 : ℕ) : ℚ) = 0 := by
    simp
  have hFtop : ((Nat.stirlingSecond k (k + 1) : ℕ) : ℚ) * ((((k + 1 : ℕ))) : ℚ) *
    ((((k + 1 - 1).factorial : ℕ)) : ℚ) ^ 2 * ((Nat.stirlingSecond (n + 1) (k + 1) : ℕ) : ℚ) = 0 := by
    have hz : Nat.stirlingSecond k (k + 1) = 0 :=
      Nat.stirlingSecond_eq_zero_of_lt (by omega)
    rw [hz]; simp
  have hbig : (∑ s ∈ Finset.range (k + 1 + 1),
    ((Nat.stirlingSecond k s : ℕ) : ℚ) * (((s : ℕ)) : ℚ) *
      ((((s - 1).factorial : ℕ)) : ℚ) ^ 2 * ((Nat.stirlingSecond (n + 1) s : ℕ) : ℚ)) =
    (∑ s ∈ Finset.range (k + 1),
      ((Nat.stirlingSecond k s : ℕ) : ℚ) * (((s : ℕ)) : ℚ) *
        ((((s - 1).factorial : ℕ)) : ℚ) ^ 2 * ((Nat.stirlingSecond (n + 1) s : ℕ) : ℚ)) := by
    rw [Finset.sum_range_succ, hFtop, add_zero]
  have hpeel : (∑ s ∈ Finset.range (k + 1 + 1),
    ((Nat.stirlingSecond k s : ℕ) : ℚ) * (((s : ℕ)) : ℚ) *
      ((((s - 1).factorial : ℕ)) : ℚ) ^ 2 * ((Nat.stirlingSecond (n + 1) s : ℕ) : ℚ)) =
    (∑ m ∈ Finset.range (k + 1),
      ((Nat.stirlingSecond k (m + 1) : ℕ) : ℚ) * ((((m + 1 : ℕ))) : ℚ) *
        ((((m + 1 - 1).factorial : ℕ)) : ℚ) ^ 2 * ((Nat.stirlingSecond (n + 1) (m + 1) : ℕ) : ℚ)) +
    (((Nat.stirlingSecond k 0 : ℕ) : ℚ) * (((0 : ℕ)) : ℚ) *
      ((((0 - 1).factorial : ℕ)) : ℚ) ^ 2 * ((Nat.stirlingSecond (n + 1) 0 : ℕ) : ℚ)) :=
    Finset.sum_range_succ' _ _
  rw [← hbig, hpeel, hF0, add_zero]
  apply Finset.sum_congr rfl
  intro m hm
  have hs : m + 1 - 1 = m := Nat.add_sub_cancel m 1
  rw [hs]
  ring


/--
[Gshift](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Bernoulli/PolyBernoulliDuality.lean)
-/
public abbrev Gshift := @_root_.Gshift_path

/--
[G_eq_T](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Bernoulli/PolyBernoulliDuality.lean)
-/
@[path]
private lemma G_eq_T_path (n k : ℕ) : Gsum n k = Tsum n k := by
  unfold Gsum Tsum
  have hsplit : ∀ m ∈ Finset.range (k + 1),
    (((m.factorial : ℕ)) : ℚ) ^ 2 * ((Nat.stirlingSecond (n + 1) (m + 1) : ℕ) : ℚ) *
      ((Nat.stirlingSecond (k + 1) (m + 1) : ℕ) : ℚ) =
    ((((m.factorial : ℕ)) : ℚ) ^ 2 * ((Nat.stirlingSecond (n + 1) (m + 1) : ℕ) : ℚ) *
      ((((m + 1 : ℕ))) : ℚ) * ((Nat.stirlingSecond k (m + 1) : ℕ) : ℚ)) +
    ((((m.factorial : ℕ)) : ℚ) ^ 2 * ((Nat.stirlingSecond (n + 1) (m + 1) : ℕ) : ℚ) *
      ((Nat.stirlingSecond k m : ℕ) : ℚ)) := by
    intro m hm
    have hS := Nat.stirlingSecond_succ_succ k m
    have c : ((Nat.stirlingSecond (k + 1) (m + 1) : ℕ) : ℚ) =
      ((((m + 1 : ℕ))) : ℚ) * ((Nat.stirlingSecond k (m + 1) : ℕ) : ℚ) +
        ((Nat.stirlingSecond k m : ℕ) : ℚ) := by
      exact_mod_cast hS
    rw [c]
    ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Gshift_path]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  unfold Dsum
  cases s with
  | zero =>
    simp only [Nat.zero_sub, Nat.factorial_zero, Nat.cast_one, one_mul, one_pow,
      Nat.stirlingSecond_succ_zero, Nat.cast_zero, zero_mul, mul_zero,
      Nat.zero_add, Nat.stirlingSecond_one_right]
    ring
  | succ s' =>
    have hsub : s' + 1 - 1 = s' := Nat.add_sub_cancel s' 1
    have hf : ((((s' + 1).factorial : ℕ)) : ℚ) =
      ((((s' + 1 : ℕ))) : ℚ) * ((((s').factorial : ℕ)) : ℚ) := by
      exact_mod_cast Nat.factorial_succ s'
    rw [hsub, hf]
    push_cast
    ring


/--
[G_eq_T](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Bernoulli/PolyBernoulliDuality.lean)
-/
public abbrev G_eq_T := @_root_.G_eq_T_path

/--
[Gsum_eq_BigG](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Bernoulli/PolyBernoulliDuality.lean)
-/
@[path]
private lemma Gsum_eq_BigG_path (n k : ℕ) : Gsum n k = BigG n k := by
  unfold Gsum BigG
  apply Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ n + k + 1))
  intro m hm hnm
  simp only [Finset.mem_range] at hm hnm
  have hle : k + 1 ≤ m := not_lt.mp hnm
  have hz : Nat.stirlingSecond (k + 1) (m + 1) = 0 :=
    Nat.stirlingSecond_eq_zero_of_lt (by omega)
  rw [hz]
  simp


/--
[Gsum_eq_BigG](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Bernoulli/PolyBernoulliDuality.lean)
-/
public abbrev Gsum_eq_BigG := @_root_.Gsum_eq_BigG_path

/--
[BigG_symm](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Bernoulli/PolyBernoulliDuality.lean)
-/
@[path]
private lemma BigG_symm_path (n k : ℕ) : BigG n k = BigG k n := by
  unfold BigG
  have hrange : n + k + 1 = k + n + 1 := by omega
  rw [hrange]
  apply Finset.sum_congr rfl
  intro m hm
  ring


/--
[BigG_symm](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Bernoulli/PolyBernoulliDuality.lean)
-/
public abbrev BigG_symm := @_root_.BigG_symm_path

/--
[Fsum_symm](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Bernoulli/PolyBernoulliDuality.lean)
-/
@[path]
private lemma Fsum_symm_path (n k : ℕ) : Fsum n k = Fsum k n := by
  rw [F_eq_T_path, ← G_eq_T_path, Gsum_eq_BigG_path, BigG_symm_path, ← Gsum_eq_BigG_path, G_eq_T_path, ← F_eq_T_path]


/--
[Fsum_symm](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Bernoulli/PolyBernoulliDuality.lean)
-/
public abbrev Fsum_symm := @_root_.Fsum_symm_path

/--
[polyBernoulli_neg_rw](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Bernoulli/PolyBernoulliDuality.lean)
-/
@[path]
private lemma polyBernoulli_neg_rw_path (n k : ℕ) (P : ℕ → ℤ → ℚ)
  (hP : ∀ n k, P n k = (-1 : ℚ) ^ n * ∑ r ∈ Finset.range (n + 1),
    (-1 : ℚ) ^ r * (Nat.factorial r : ℚ) * (Nat.stirlingSecond n r : ℚ) /
      ((((r + 1 : ℕ) : ℚ)) ^ k)) :
  P n (-(k : ℤ)) = Fsum n k := by
  rw [hP]
  unfold Fsum
  apply congrArg
  apply Finset.sum_congr rfl
  intro r hr
  have h2 : ((((r + 1 : ℕ) : ℚ)) ^ (-(k : ℤ))) = ((((r + 1) ^ k : ℕ) : ℚ))⁻¹ := by
    rw [zpow_neg, zpow_natCast, Nat.cast_pow]
  rw [h2, div_eq_mul_inv, inv_inv]
open scoped BigOperators


/--
[polyBernoulli_neg_rw](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Bernoulli/PolyBernoulliDuality.lean)
-/
public abbrev polyBernoulli_neg_rw := @_root_.polyBernoulli_neg_rw_path


/--
[arakawa_kaneko_duality](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Bernoulli/PolyBernoulliDuality.lean)
-/
@[path]
private lemma arakawa_kaneko_duality_path
  {n k : ℕ} :
-- imply
  polyBernoulli n (-(k : ℤ)) = polyBernoulli k (-(n : ℤ)) := by
-- proof
  have hP : ∀ a b, polyBernoulli a b = (-1 : ℚ) ^ a * ∑ r ∈ Finset.range (a + 1),
    (-1 : ℚ) ^ r * (Nat.factorial r : ℚ) * (Nat.stirlingSecond a r : ℚ) /
      ((((r + 1 : ℕ) : ℚ)) ^ b) := fun a b => rfl
  have e1 := polyBernoulli_neg_rw_path n k polyBernoulli hP
  have e2 := polyBernoulli_neg_rw_path k n polyBernoulli hP
  rw [e1, e2]
  exact Fsum_symm_path n k


-- created on 2026-10-20
-- updated on 2026-12-30