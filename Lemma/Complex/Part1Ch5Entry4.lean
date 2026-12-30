module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Theorem.Analysis.SpecialFunctions.Part1Ch5Entry4
open scoped Nat Real BigOperators Interval Polynomial
open Asymptotics Filter Finset Complex Topology
open Ramanujan.Part1Ch5.Entry4 hiding eulerian_succ_ge choose_succ_right_ℂ key_id key_id_cast coeff_add eulerian_expand pascal_cast worp_step worpitzky summable_entry4 summable_choose_shift tsum_choose_shift ramanujan_part1_ch5_entry4
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[eulerian_succ_ge](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch5Entry4.lean)
-/
@[path]
private lemma main : ∀ (n j : ℕ), eulerianNumber (n+1) (n+1+j) = 0 := by
  intro n
  induction n with
  | zero =>
    intro j
    cases j with
    | zero => simp [eulerianNumber]
    | succ j => simp [eulerianNumber]
  | succ n ih =>
    intro j
    have h1' : eulerianNumber (n+1) (n+1+1+j) = 0 := by
      have h := ih (j+1)
      convert h using 2
      omega
    have h2 : eulerianNumber (n+1+1) (n+1+1+j)
      = (n+1+1+j+1) * eulerianNumber (n+1) (n+1+1+j)
        + (n+1+1-(n+1+1+j)) * (if n+1+1+j = 0 then 0 else eulerianNumber (n+1) (n+1+1+j-1)) := by
          simp only [eulerianNumber]
    have hC : n + 1 + 1 - (n + 1 + 1 + j) = 0 := by omega
    rw [h2, hC, zero_mul, add_zero, h1', mul_zero]


/--
[eulerian_succ_ge](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch5Entry4.lean)
-/
public abbrev eulerian_succ_ge := @_root_.main


/--
[choose_succ_right_ℂ](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch5Entry4.lean)
-/
@[path]
private lemma choose_succ_right_ℂ_path (a N : ℕ) :
  ((a.choose (N+1) : ℕ) : ℂ) * ((N + 1 : ℕ) : ℂ)
    = ((a.choose N : ℕ) : ℂ) * (((a : ℕ) : ℂ) - ((N : ℕ) : ℂ)) := by
  have hnat : a.choose (N+1) * (N+1) = a.choose N * (a - N) :=
    Nat.choose_succ_right_eq a N
  have h2 : ((((a.choose (N+1) * (N+1) : ℕ))) : ℂ)
    = ((((a.choose N * (a - N) : ℕ))) : ℂ) := by
    exact_mod_cast hnat
  push_cast at h2 ⊢
  by_cases hle : N ≤ a
  · have hsub : ((((a - N : ℕ))) : ℂ) = (((a : ℕ) : ℂ) - ((N : ℕ) : ℂ)) :=
    Nat.cast_sub hle
    rwa [hsub] at h2
  · have h1 : a.choose N = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h3 : a.choose (N+1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h1, h3]


/--
[choose_succ_right_ℂ](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch5Entry4.lean)
-/
public abbrev choose_succ_right_ℂ := @_root_.choose_succ_right_ℂ_path


/--
[key_id](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch5Entry4.lean)
-/
@[path]
private lemma key_id_path (k m N : ℕ) (hm : m ≤ N) :
  ((k + 1 : ℕ) : ℂ) * ((((k + (N - m)).choose N : ℕ)) : ℂ)
    = (((m + 1 : ℕ)) : ℂ) * ((((k + (N - m)).choose N : ℕ)) : ℂ)
      + (((N + 1 : ℕ)) : ℂ) * ((((k + (N - m)).choose (N+1) : ℕ)) : ℂ) := by
  have hcast : ((((k + (N - m) : ℕ))) : ℂ)
    = ((k : ℕ) : ℂ) + ((N : ℕ) : ℂ) - ((m : ℕ) : ℂ) := by
    have heq : k + (N - m) = k + N - m := by omega
    have hm2 : m ≤ k + N := by omega
    have hsub2 : ((((k + N - m : ℕ))) : ℂ)
      = ((((k + N : ℕ))) : ℂ) - (((m : ℕ)) : ℂ) :=
      Nat.cast_sub hm2
    rw [heq, hsub2]
    push_cast
    ring
  have hchoice := choose_succ_right_ℂ_path (k + (N - m)) N
  have hkk : (((k + 1 : ℕ)) : ℂ)
    = (((m + 1 : ℕ)) : ℂ) + (((((k + (N - m) : ℕ))) : ℂ) - ((N : ℕ) : ℂ)) := by
      rw [hcast]
      push_cast
      ring
  calc ((k + 1 : ℕ) : ℂ) * (((k + (N - m)).choose N : ℕ) : ℂ)
    = (((m + 1 : ℕ) : ℂ) + (((((k + (N - m) : ℕ))) : ℂ) - ((N : ℕ) : ℂ)))
      * ((((k + (N - m)).choose N : ℕ)) : ℂ) := by
        rw [← hkk]
    _ = (((m + 1 : ℕ)) : ℂ) * ((((k + (N - m)).choose N : ℕ)) : ℂ)
      + (((N + 1 : ℕ)) : ℂ) * ((((k + (N - m)).choose (N+1) : ℕ)) : ℂ) := by
      have hcc : (((((k + (N - m) : ℕ))) : ℂ) - ((N : ℕ) : ℂ))
        * ((((k + (N - m)).choose N : ℕ)) : ℂ)
        = ((((N + 1 : ℕ))) : ℂ) * ((((k + (N - m)).choose (N+1) : ℕ)) : ℂ) := by
          linear_combination -hchoice
      rw [add_mul, hcc]


/--
[key_id](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch5Entry4.lean)
-/
public abbrev key_id := @_root_.key_id_path


/--
[key_id_cast](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch5Entry4.lean)
-/
@[path]
private lemma key_id_cast_path (k m N : ℕ) (hm : m ≤ N) :
  (↑(k + 1) : ℂ) * (↑((k + (N - m)).choose N) : ℂ)
    = (↑(m + 1) : ℂ) * (↑((k + (N - m)).choose N) : ℂ)
      + (↑(N + 1) : ℂ) * (↑((k + (N - m)).choose (N + 1)) : ℂ) :=
  key_id_path k m N hm


/--
[key_id_cast](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch5Entry4.lean)
-/
public abbrev key_id_cast := @_root_.key_id_cast_path


/--
[coeff_add](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch5Entry4.lean)
-/
@[path]
private lemma coeff_add_path (m n : ℕ) (hm : m ≤ n + 1) :
  (↑(m + 1) : ℂ) + (↑(n + 1 - m) : ℂ) = (↑(n + 1 + 1) : ℂ) := by
  have hnat : m + 1 + (n + 1 - m) = n + 1 + 1 := by omega
  exact_mod_cast hnat


/--
[coeff_add](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch5Entry4.lean)
-/
public abbrev coeff_add := @_root_.coeff_add_path


/--
[eulerian_expand](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch5Entry4.lean)
-/
@[path]
private lemma eulerian_expand_path (n m : ℕ) :
  (↑(eulerianNumber (n + 1 + 1) m) : ℂ)
    = (↑(m + 1) : ℂ) * (↑(eulerianNumber (n + 1) m) : ℂ)
      + (↑(n + 1 + 1 - m) : ℂ)
        * (if m = 0 then (0 : ℂ) else (↑(eulerianNumber (n + 1) (m - 1)) : ℂ)) := by
  have hnat : eulerianNumber (n + 1 + 1) m
    = (m + 1) * eulerianNumber (n + 1) m
      + (n + 1 + 1 - m) * (if m = 0 then 0 else eulerianNumber (n + 1) (m - 1)) := by
        simp only [eulerianNumber]
  exact_mod_cast hnat


/--
[eulerian_expand](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch5Entry4.lean)
-/
public abbrev eulerian_expand := @_root_.eulerian_expand_path


/--
[pascal_cast](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch5Entry4.lean)
-/
@[path]
private lemma pascal_cast_path (n k m : ℕ) (hm : m ≤ n + 1) :
  (↑((k + (n + 1 + 1) - m).choose (n + 1 + 1)) : ℂ)
    = (↑((k + (n + 1) - m).choose (n + 1)) : ℂ)
      + (↑((k + (n + 1) - m).choose (n + 1 + 1)) : ℂ) := by
  have htop : k + (n + 1 + 1) - m = (k + (n + 1) - m) + 1 := by omega
  have h := Nat.choose_succ_succ (k + (n + 1) - m) (n + 1)
  rw [htop]
  exact_mod_cast h


/--
[pascal_cast](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch5Entry4.lean)
-/
public abbrev pascal_cast := @_root_.pascal_cast_path


/--
[worp_step](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch5Entry4.lean)
-/
@[path]
private lemma worp_step_path (n k : ℕ) :
  ((↑k + 1 : ℂ)) * (∑ m ∈ Finset.range (n + 1),
    (↑(eulerianNumber (n + 1) m) : ℂ) * (↑((k + (n + 1) - m).choose (n + 1)) : ℂ))
  = ∑ m ∈ Finset.range (n + 1 + 1),
    (↑(eulerianNumber (n + 1 + 1) m) : ℂ)
      * (↑((k + (n + 1 + 1) - m).choose (n + 1 + 1)) : ℂ) := by
  have hk : ((↑k + 1 : ℂ)) = (↑(k + 1) : ℂ) := by push_cast; ring
  have hterm : ∀ m ∈ Finset.range (n + 1),
    (↑(k + 1) : ℂ) * ((↑(eulerianNumber (n + 1) m) : ℂ)
      * (↑((k + (n + 1) - m).choose (n + 1)) : ℂ))
    = (↑(m + 1) : ℂ) * (↑(eulerianNumber (n + 1) m) : ℂ)
      * (↑((k + (n + 1) - m).choose (n + 1)) : ℂ)
      + (↑(n + 1 + 1) : ℂ) * (↑(eulerianNumber (n + 1) m) : ℂ)
        * (↑((k + (n + 1) - m).choose (n + 1 + 1)) : ℂ) := by
    intro m hm
    have hmle : m ≤ n + 1 := by
      have hmem := Finset.mem_range.mp hm
      omega
    have hform : k + (n + 1 - m) = k + (n + 1) - m := by omega
    have hkey := key_id_cast_path k m (n + 1) hmle
    rw [hform] at hkey
    calc (↑(k + 1) : ℂ) * ((↑(eulerianNumber (n + 1) m) : ℂ)
      * (↑((k + (n + 1) - m).choose (n + 1)) : ℂ))
      = (↑(eulerianNumber (n + 1) m) : ℂ) * ((↑(k + 1) : ℂ)
        * (↑((k + (n + 1) - m).choose (n + 1)) : ℂ)) := by ring
      _ = (↑(eulerianNumber (n + 1) m) : ℂ) * ((↑(m + 1) : ℂ)
        * (↑((k + (n + 1) - m).choose (n + 1)) : ℂ)
        + (↑(n + 1 + 1) : ℂ) * (↑((k + (n + 1) - m).choose (n + 1 + 1)) : ℂ)) := by
          rw [hkey]
      _ = (↑(m + 1) : ℂ) * (↑(eulerianNumber (n + 1) m) : ℂ)
        * (↑((k + (n + 1) - m).choose (n + 1)) : ℂ)
        + (↑(n + 1 + 1) : ℂ) * (↑(eulerianNumber (n + 1) m) : ℂ)
          * (↑((k + (n + 1) - m).choose (n + 1 + 1)) : ℂ) := by ring
  have hA : (↑(k + 1) : ℂ) * (∑ m ∈ Finset.range (n + 1),
    (↑(eulerianNumber (n + 1) m) : ℂ) * (↑((k + (n + 1) - m).choose (n + 1)) : ℂ))
    = (∑ m ∈ Finset.range (n + 1), (↑(m + 1) : ℂ)
      * (↑(eulerianNumber (n + 1) m) : ℂ)
      * (↑((k + (n + 1) - m).choose (n + 1)) : ℂ))
      + (∑ m ∈ Finset.range (n + 1), (↑(n + 1 + 1) : ℂ)
        * (↑(eulerianNumber (n + 1) m) : ℂ)
        * (↑((k + (n + 1) - m).choose (n + 1 + 1)) : ℂ)) := by
    calc (↑(k + 1) : ℂ) * (∑ m ∈ Finset.range (n + 1),
      (↑(eulerianNumber (n + 1) m) : ℂ) * (↑((k + (n + 1) - m).choose (n + 1)) : ℂ))
      = ∑ m ∈ Finset.range (n + 1), ((↑(m + 1) : ℂ)
        * (↑(eulerianNumber (n + 1) m) : ℂ)
        * (↑((k + (n + 1) - m).choose (n + 1)) : ℂ)
        + (↑(n + 1 + 1) : ℂ) * (↑(eulerianNumber (n + 1) m) : ℂ)
          * (↑((k + (n + 1) - m).choose (n + 1 + 1)) : ℂ)) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl hterm
      _ = (∑ m ∈ Finset.range (n + 1), (↑(m + 1) : ℂ)
        * (↑(eulerianNumber (n + 1) m) : ℂ)
        * (↑((k + (n + 1) - m).choose (n + 1)) : ℂ))
        + (∑ m ∈ Finset.range (n + 1), (↑(n + 1 + 1) : ℂ)
          * (↑(eulerianNumber (n + 1) m) : ℂ)
          * (↑((k + (n + 1) - m).choose (n + 1 + 1)) : ℂ)) :=
        Finset.sum_add_distrib
  have e1 : (∑ m ∈ Finset.range (n + 1 + 1),
    (↑(eulerianNumber (n + 1 + 1) m) : ℂ)
      * (↑((k + (n + 1 + 1) - m).choose (n + 1 + 1)) : ℂ))
    = (∑ m ∈ Finset.range (n + 1 + 1), (↑(m + 1) : ℂ)
      * (↑(eulerianNumber (n + 1) m) : ℂ)
      * (↑((k + (n + 1 + 1) - m).choose (n + 1 + 1)) : ℂ))
      + (∑ m ∈ Finset.range (n + 1 + 1), (↑(n + 1 + 1 - m) : ℂ)
        * (if m = 0 then (0 : ℂ) else (↑(eulerianNumber (n + 1) (m - 1)) : ℂ))
        * (↑((k + (n + 1 + 1) - m).choose (n + 1 + 1)) : ℂ)) := by
    have hpt : ∀ m ∈ Finset.range (n + 1 + 1),
      (↑(eulerianNumber (n + 1 + 1) m) : ℂ)
        * (↑((k + (n + 1 + 1) - m).choose (n + 1 + 1)) : ℂ)
      = ((↑(m + 1) : ℂ) * (↑(eulerianNumber (n + 1) m) : ℂ)
        * (↑((k + (n + 1 + 1) - m).choose (n + 1 + 1)) : ℂ)
        + (↑(n + 1 + 1 - m) : ℂ)
          * (if m = 0 then (0 : ℂ) else (↑(eulerianNumber (n + 1) (m - 1)) : ℂ))
          * (↑((k + (n + 1 + 1) - m).choose (n + 1 + 1)) : ℂ)) := by
      intro m hm
      have he := eulerian_expand_path n m
      calc (↑(eulerianNumber (n + 1 + 1) m) : ℂ)
        * (↑((k + (n + 1 + 1) - m).choose (n + 1 + 1)) : ℂ)
        = ((↑(m + 1) : ℂ) * (↑(eulerianNumber (n + 1) m) : ℂ)
          + (↑(n + 1 + 1 - m) : ℂ)
            * (if m = 0 then (0 : ℂ) else (↑(eulerianNumber (n + 1) (m - 1)) : ℂ)))
          * (↑((k + (n + 1 + 1) - m).choose (n + 1 + 1)) : ℂ) := by
            rw [he]
        _ = ((↑(m + 1) : ℂ) * (↑(eulerianNumber (n + 1) m) : ℂ)
          * (↑((k + (n + 1 + 1) - m).choose (n + 1 + 1)) : ℂ)
          + (↑(n + 1 + 1 - m) : ℂ)
            * (if m = 0 then (0 : ℂ) else (↑(eulerianNumber (n + 1) (m - 1)) : ℂ))
            * (↑((k + (n + 1 + 1) - m).choose (n + 1 + 1)) : ℂ)) := by
              ring
    calc (∑ m ∈ Finset.range (n + 1 + 1),
      (↑(eulerianNumber (n + 1 + 1) m) : ℂ)
        * (↑((k + (n + 1 + 1) - m).choose (n + 1 + 1)) : ℂ))
      = ∑ m ∈ Finset.range (n + 1 + 1), ((↑(m + 1) : ℂ)
        * (↑(eulerianNumber (n + 1) m) : ℂ)
        * (↑((k + (n + 1 + 1) - m).choose (n + 1 + 1)) : ℂ)
        + (↑(n + 1 + 1 - m) : ℂ)
          * (if m = 0 then (0 : ℂ) else (↑(eulerianNumber (n + 1) (m - 1)) : ℂ))
          * (↑((k + (n + 1 + 1) - m).choose (n + 1 + 1)) : ℂ)) :=
        Finset.sum_congr rfl hpt
      _ = (∑ m ∈ Finset.range (n + 1 + 1), (↑(m + 1) : ℂ)
        * (↑(eulerianNumber (n + 1) m) : ℂ)
        * (↑((k + (n + 1 + 1) - m).choose (n + 1 + 1)) : ℂ))
        + (∑ m ∈ Finset.range (n + 1 + 1), (↑(n + 1 + 1 - m) : ℂ)
          * (if m = 0 then (0 : ℂ) else (↑(eulerianNumber (n + 1) (m - 1)) : ℂ))
          * (↑((k + (n + 1 + 1) - m).choose (n + 1 + 1)) : ℂ)) :=
        Finset.sum_add_distrib
  have hlast : (↑(n + 1 + 1) : ℂ) * (↑(eulerianNumber (n + 1) (n + 1)) : ℂ)
    * (↑((k + (n + 1 + 1) - (n + 1)).choose (n + 1 + 1)) : ℂ) = 0 := by
    have hz : eulerianNumber (n + 1) (n + 1) = 0 := by
      have h := main n 0
      simpa using h
    rw [hz]
    simp
  have e2 : (∑ m ∈ Finset.range (n + 1 + 1), (↑(m + 1) : ℂ)
    * (↑(eulerianNumber (n + 1) m) : ℂ)
    * (↑((k + (n + 1 + 1) - m).choose (n + 1 + 1)) : ℂ))
    = (∑ m ∈ Finset.range (n + 1), (↑(m + 1) : ℂ)
      * (↑(eulerianNumber (n + 1) m) : ℂ)
      * (↑((k + (n + 1) - m).choose (n + 1)) : ℂ))
    + (∑ m ∈ Finset.range (n + 1), (↑(m + 1) : ℂ)
      * (↑(eulerianNumber (n + 1) m) : ℂ)
      * (↑((k + (n + 1) - m).choose (n + 1 + 1)) : ℂ)) := by
    have hpeel : (∑ m ∈ Finset.range (n + 1 + 1), (↑(m + 1) : ℂ)
      * (↑(eulerianNumber (n + 1) m) : ℂ)
      * (↑((k + (n + 1 + 1) - m).choose (n + 1 + 1)) : ℂ))
      = (∑ m ∈ Finset.range (n + 1), (↑(m + 1) : ℂ)
        * (↑(eulerianNumber (n + 1) m) : ℂ)
        * (↑((k + (n + 1 + 1) - m).choose (n + 1 + 1)) : ℂ))
      + (↑(n + 1 + 1) : ℂ) * (↑(eulerianNumber (n + 1) (n + 1)) : ℂ)
        * (↑((k + (n + 1 + 1) - (n + 1)).choose (n + 1 + 1)) : ℂ) := by
          rw [Finset.sum_range_succ]
    rw [hpeel, hlast, add_zero]
    have hpm : ∀ m ∈ Finset.range (n + 1),
      (↑(m + 1) : ℂ) * (↑(eulerianNumber (n + 1) m) : ℂ)
        * (↑((k + (n + 1 + 1) - m).choose (n + 1 + 1)) : ℂ)
      = (↑(m + 1) : ℂ) * (↑(eulerianNumber (n + 1) m) : ℂ)
        * (↑((k + (n + 1) - m).choose (n + 1)) : ℂ)
        + (↑(m + 1) : ℂ) * (↑(eulerianNumber (n + 1) m) : ℂ)
          * (↑((k + (n + 1) - m).choose (n + 1 + 1)) : ℂ) := by
      intro m hm
      have hmle : m ≤ n + 1 := by
        have hmem := Finset.mem_range.mp hm
        omega
      have hp := pascal_cast_path n k m hmle
      calc (↑(m + 1) : ℂ) * (↑(eulerianNumber (n + 1) m) : ℂ)
        * (↑((k + (n + 1 + 1) - m).choose (n + 1 + 1)) : ℂ)
        = (↑(m + 1) : ℂ) * (↑(eulerianNumber (n + 1) m) : ℂ)
          * ((↑((k + (n + 1) - m).choose (n + 1)) : ℂ)
            + (↑((k + (n + 1) - m).choose (n + 1 + 1)) : ℂ)) := by
              rw [hp]
        _ = (↑(m + 1) : ℂ) * (↑(eulerianNumber (n + 1) m) : ℂ)
          * (↑((k + (n + 1) - m).choose (n + 1)) : ℂ)
          + (↑(m + 1) : ℂ) * (↑(eulerianNumber (n + 1) m) : ℂ)
            * (↑((k + (n + 1) - m).choose (n + 1 + 1)) : ℂ) := by
              ring
    calc (∑ m ∈ Finset.range (n + 1), (↑(m + 1) : ℂ)
      * (↑(eulerianNumber (n + 1) m) : ℂ)
      * (↑((k + (n + 1 + 1) - m).choose (n + 1 + 1)) : ℂ))
      = ∑ m ∈ Finset.range (n + 1), ((↑(m + 1) : ℂ)
        * (↑(eulerianNumber (n + 1) m) : ℂ)
        * (↑((k + (n + 1) - m).choose (n + 1)) : ℂ)
        + (↑(m + 1) : ℂ) * (↑(eulerianNumber (n + 1) m) : ℂ)
          * (↑((k + (n + 1) - m).choose (n + 1 + 1)) : ℂ)) :=
        Finset.sum_congr rfl hpm
      _ = (∑ m ∈ Finset.range (n + 1), (↑(m + 1) : ℂ)
        * (↑(eulerianNumber (n + 1) m) : ℂ)
        * (↑((k + (n + 1) - m).choose (n + 1)) : ℂ))
        + (∑ m ∈ Finset.range (n + 1), (↑(m + 1) : ℂ)
          * (↑(eulerianNumber (n + 1) m) : ℂ)
          * (↑((k + (n + 1) - m).choose (n + 1 + 1)) : ℂ)) :=
        Finset.sum_add_distrib
  have e3 : (∑ m ∈ Finset.range (n + 1 + 1), (↑(n + 1 + 1 - m) : ℂ)
    * (if m = 0 then (0 : ℂ) else (↑(eulerianNumber (n + 1) (m - 1)) : ℂ))
    * (↑((k + (n + 1 + 1) - m).choose (n + 1 + 1)) : ℂ))
    = (∑ j ∈ Finset.range (n + 1), (↑(n + 1 - j) : ℂ)
      * (↑(eulerianNumber (n + 1) j) : ℂ)
      * (↑((k + (n + 1) - j).choose (n + 1 + 1)) : ℂ)) := by
    have hpeel2 : (∑ m ∈ Finset.range (n + 1 + 1), (↑(n + 1 + 1 - m) : ℂ)
      * (if m = 0 then (0 : ℂ) else (↑(eulerianNumber (n + 1) (m - 1)) : ℂ))
      * (↑((k + (n + 1 + 1) - m).choose (n + 1 + 1)) : ℂ))
      = (∑ j ∈ Finset.range (n + 1), (↑(n + 1 + 1 - (j + 1)) : ℂ)
        * (if j + 1 = 0 then (0 : ℂ) else (↑(eulerianNumber (n + 1) (j + 1 - 1)) : ℂ))
        * (↑((k + (n + 1 + 1) - (j + 1)).choose (n + 1 + 1)) : ℂ))
      + (↑(n + 1 + 1 - 0) : ℂ)
        * (if (0 : ℕ) = 0 then (0 : ℂ) else (↑(eulerianNumber (n + 1) (0 - 1)) : ℂ))
        * (↑((k + (n + 1 + 1) - 0).choose (n + 1 + 1)) : ℂ) := by
          rw [Finset.sum_range_succ']
    have hf0 : (↑(n + 1 + 1 - 0) : ℂ)
      * (if (0 : ℕ) = 0 then (0 : ℂ) else (↑(eulerianNumber (n + 1) (0 - 1)) : ℂ))
      * (↑((k + (n + 1 + 1) - 0).choose (n + 1 + 1)) : ℂ) = 0 := by
        simp
    rw [hpeel2, hf0, add_zero]
    have hpt3 : ∀ j ∈ Finset.range (n + 1),
      (↑(n + 1 + 1 - (j + 1)) : ℂ)
        * (if j + 1 = 0 then (0 : ℂ) else (↑(eulerianNumber (n + 1) (j + 1 - 1)) : ℂ))
        * (↑((k + (n + 1 + 1) - (j + 1)).choose (n + 1 + 1)) : ℂ)
      = (↑(n + 1 - j) : ℂ) * (↑(eulerianNumber (n + 1) j) : ℂ)
        * (↑((k + (n + 1) - j).choose (n + 1 + 1)) : ℂ) := by
      intro j hj
      have ha1 : n + 1 + 1 - (j + 1) = n + 1 - j := by omega
      have ha2 : k + (n + 1 + 1) - (j + 1) = k + (n + 1) - j := by omega
      have ha3 : j + 1 - 1 = j := by omega
      have hif : (if j + 1 = 0 then (0 : ℂ)
        else (↑(eulerianNumber (n + 1) (j + 1 - 1)) : ℂ))
        = (↑(eulerianNumber (n + 1) (j + 1 - 1)) : ℂ) := by
          simp
      rw [hif, ha1, ha2, ha3]
    exact Finset.sum_congr rfl hpt3
  have e4 : (∑ m ∈ Finset.range (n + 1), (↑(m + 1) : ℂ)
    * (↑(eulerianNumber (n + 1) m) : ℂ)
    * (↑((k + (n + 1) - m).choose (n + 1 + 1)) : ℂ))
    + (∑ m ∈ Finset.range (n + 1), (↑(n + 1 - m) : ℂ)
      * (↑(eulerianNumber (n + 1) m) : ℂ)
      * (↑((k + (n + 1) - m).choose (n + 1 + 1)) : ℂ))
    = (∑ m ∈ Finset.range (n + 1), (↑(n + 1 + 1) : ℂ)
      * (↑(eulerianNumber (n + 1) m) : ℂ)
      * (↑((k + (n + 1) - m).choose (n + 1 + 1)) : ℂ)) := by
    have hpt4 : ∀ m ∈ Finset.range (n + 1),
      (↑(m + 1) : ℂ) * (↑(eulerianNumber (n + 1) m) : ℂ)
        * (↑((k + (n + 1) - m).choose (n + 1 + 1)) : ℂ)
      + (↑(n + 1 - m) : ℂ) * (↑(eulerianNumber (n + 1) m) : ℂ)
        * (↑((k + (n + 1) - m).choose (n + 1 + 1)) : ℂ)
      = (↑(n + 1 + 1) : ℂ) * (↑(eulerianNumber (n + 1) m) : ℂ)
        * (↑((k + (n + 1) - m).choose (n + 1 + 1)) : ℂ) := by
      intro m hm
      have hmle : m ≤ n + 1 := by
        have hmem := Finset.mem_range.mp hm
        omega
      have hc := coeff_add_path m n hmle
      calc (↑(m + 1) : ℂ) * (↑(eulerianNumber (n + 1) m) : ℂ)
        * (↑((k + (n + 1) - m).choose (n + 1 + 1)) : ℂ)
        + (↑(n + 1 - m) : ℂ) * (↑(eulerianNumber (n + 1) m) : ℂ)
          * (↑((k + (n + 1) - m).choose (n + 1 + 1)) : ℂ)
        = ((↑(m + 1) : ℂ) + (↑(n + 1 - m) : ℂ))
          * (↑(eulerianNumber (n + 1) m) : ℂ)
          * (↑((k + (n + 1) - m).choose (n + 1 + 1)) : ℂ) := by
            ring
        _ = (↑(n + 1 + 1) : ℂ) * (↑(eulerianNumber (n + 1) m) : ℂ)
          * (↑((k + (n + 1) - m).choose (n + 1 + 1)) : ℂ) := by
            rw [hc]
    calc (∑ m ∈ Finset.range (n + 1), (↑(m + 1) : ℂ)
      * (↑(eulerianNumber (n + 1) m) : ℂ)
      * (↑((k + (n + 1) - m).choose (n + 1 + 1)) : ℂ))
      + (∑ m ∈ Finset.range (n + 1), (↑(n + 1 - m) : ℂ)
        * (↑(eulerianNumber (n + 1) m) : ℂ)
        * (↑((k + (n + 1) - m).choose (n + 1 + 1)) : ℂ))
      = ∑ m ∈ Finset.range (n + 1), ((↑(m + 1) : ℂ)
        * (↑(eulerianNumber (n + 1) m) : ℂ)
        * (↑((k + (n + 1) - m).choose (n + 1 + 1)) : ℂ)
        + (↑(n + 1 - m) : ℂ) * (↑(eulerianNumber (n + 1) m) : ℂ)
          * (↑((k + (n + 1) - m).choose (n + 1 + 1)) : ℂ)) :=
        (Finset.sum_add_distrib).symm
      _ = (∑ m ∈ Finset.range (n + 1), (↑(n + 1 + 1) : ℂ)
        * (↑(eulerianNumber (n + 1) m) : ℂ)
        * (↑((k + (n + 1) - m).choose (n + 1 + 1)) : ℂ)) :=
        Finset.sum_congr rfl hpt4
  have hB : (∑ m ∈ Finset.range (n + 1 + 1),
    (↑(eulerianNumber (n + 1 + 1) m) : ℂ)
      * (↑((k + (n + 1 + 1) - m).choose (n + 1 + 1)) : ℂ))
    = (∑ m ∈ Finset.range (n + 1), (↑(m + 1) : ℂ)
      * (↑(eulerianNumber (n + 1) m) : ℂ)
      * (↑((k + (n + 1) - m).choose (n + 1)) : ℂ))
      + (∑ m ∈ Finset.range (n + 1), (↑(n + 1 + 1) : ℂ)
        * (↑(eulerianNumber (n + 1) m) : ℂ)
        * (↑((k + (n + 1) - m).choose (n + 1 + 1)) : ℂ)) := by
    calc (∑ m ∈ Finset.range (n + 1 + 1),
      (↑(eulerianNumber (n + 1 + 1) m) : ℂ)
        * (↑((k + (n + 1 + 1) - m).choose (n + 1 + 1)) : ℂ))
      = ((∑ m ∈ Finset.range (n + 1 + 1), (↑(m + 1) : ℂ)
        * (↑(eulerianNumber (n + 1) m) : ℂ)
        * (↑((k + (n + 1 + 1) - m).choose (n + 1 + 1)) : ℂ))
        + (∑ m ∈ Finset.range (n + 1 + 1), (↑(n + 1 + 1 - m) : ℂ)
          * (if m = 0 then (0 : ℂ) else (↑(eulerianNumber (n + 1) (m - 1)) : ℂ))
          * (↑((k + (n + 1 + 1) - m).choose (n + 1 + 1)) : ℂ))) := e1
      _ = ((∑ m ∈ Finset.range (n + 1), (↑(m + 1) : ℂ)
        * (↑(eulerianNumber (n + 1) m) : ℂ)
        * (↑((k + (n + 1) - m).choose (n + 1)) : ℂ))
        + (∑ m ∈ Finset.range (n + 1), (↑(m + 1) : ℂ)
          * (↑(eulerianNumber (n + 1) m) : ℂ)
          * (↑((k + (n + 1) - m).choose (n + 1 + 1)) : ℂ)))
        + (∑ j ∈ Finset.range (n + 1), (↑(n + 1 - j) : ℂ)
          * (↑(eulerianNumber (n + 1) j) : ℂ)
          * (↑((k + (n + 1) - j).choose (n + 1 + 1)) : ℂ)) := by
            rw [e2, e3]
      _ = (∑ m ∈ Finset.range (n + 1), (↑(m + 1) : ℂ)
        * (↑(eulerianNumber (n + 1) m) : ℂ)
        * (↑((k + (n + 1) - m).choose (n + 1)) : ℂ))
        + (∑ m ∈ Finset.range (n + 1), (↑(n + 1 + 1) : ℂ)
          * (↑(eulerianNumber (n + 1) m) : ℂ)
          * (↑((k + (n + 1) - m).choose (n + 1 + 1)) : ℂ)) := by
            rw [add_assoc, e4]
  rw [hk, hA, ← hB]


/--
[worp_step](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch5Entry4.lean)
-/
public abbrev worp_step := @_root_.worp_step_path


/--
[worpitzky](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch5Entry4.lean)
-/
@[path]
private lemma worpitzky_path (n k : ℕ) :
  ((↑k + 1 : ℂ)) ^ (n + 1)
    = ∑ m ∈ Finset.range (n + 1),
      (↑(eulerianNumber (n + 1) m) : ℂ) * (↑((k + (n + 1) - m).choose (n + 1)) : ℂ) := by
  induction n with
  | zero =>
    have hA10 : eulerianNumber (0 + 1) 0 = 1 := by simp [eulerianNumber]
    have hC : (k + (0 + 1) - 0).choose (0 + 1) = k + 1 := by
      simp [Nat.choose_one_right]
    have hsum : (∑ m ∈ Finset.range (0 + 1),
      (↑(eulerianNumber (0 + 1) m) : ℂ) * (↑((k + (0 + 1) - m).choose (0 + 1)) : ℂ))
      = (↑(eulerianNumber (0 + 1) 0) : ℂ) * (↑((k + (0 + 1) - 0).choose (0 + 1)) : ℂ) := by
        rw [show (0 : ℕ) + 1 = 1 from rfl, Finset.sum_range_one]
    rw [pow_one, hsum, hA10, hC]
    push_cast
    ring
  | succ n ih =>
    have hws := worp_step_path n k
    calc ((↑k + 1 : ℂ) ^ ((n + 1) + 1))
      = (((↑k + 1 : ℂ) ^ (n + 1))) * (((↑k + 1 : ℂ))) := pow_succ _ _
      _ = (∑ m ∈ Finset.range (n + 1),
        (↑(eulerianNumber (n + 1) m) : ℂ) * (↑((k + (n + 1) - m).choose (n + 1)) : ℂ))
        * (((↑k + 1 : ℂ))) := by rw [ih]
      _ = ((↑k + 1 : ℂ)) * (∑ m ∈ Finset.range (n + 1),
        (↑(eulerianNumber (n + 1) m) : ℂ) * (↑((k + (n + 1) - m).choose (n + 1)) : ℂ)) := by
          ring
      _ = ∑ m ∈ Finset.range (n + 1 + 1),
        (↑(eulerianNumber (n + 1 + 1) m) : ℂ)
          * (↑((k + (n + 1 + 1) - m).choose (n + 1 + 1)) : ℂ) := hws


/--
[worpitzky](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch5Entry4.lean)
-/
public abbrev worpitzky := @_root_.worpitzky_path


/--
[summable_entry4](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch5Entry4.lean)
-/
@[path]
private lemma summable_entry4_path (n : ℕ) (p : ℂ) (hp : ‖p‖ < 1) :
  Summable (fun k : ℕ => (↑k + 1 : ℂ) ^ n * (-p) ^ k) := by
  have hpx : ‖-p‖ < 1 := by rwa [norm_neg]
  have hexpand : ∀ k : ℕ, (↑k + 1 : ℂ) ^ n * (-p) ^ k
    = ∑ i ∈ Finset.range (n + 1),
      (↑(n.choose i) : ℂ) * ((↑k : ℂ) ^ i * (-p) ^ k) := by
    intro k
    have h := add_pow (↑k : ℂ) 1 n
    calc (↑k + 1 : ℂ) ^ n * (-p) ^ k
      = (∑ m ∈ Finset.range (n + 1), (↑k : ℂ) ^ m * 1 ^ (n - m) * (↑(n.choose m) : ℂ))
        * (-p) ^ k := by rw [h]
      _ = ∑ i ∈ Finset.range (n + 1),
        (↑(n.choose i) : ℂ) * ((↑k : ℂ) ^ i * (-p) ^ k) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl (fun i hi => by ring)
  have hfun : (fun k : ℕ => (↑k + 1 : ℂ) ^ n * (-p) ^ k)
    = (fun k : ℕ => ∑ i ∈ Finset.range (n + 1),
      (↑(n.choose i) : ℂ) * ((↑k : ℂ) ^ i * (-p) ^ k)) :=
    funext hexpand
  rw [hfun]
  apply summable_sum
  intro i hi
  exact (summable_pow_mul_geometric_of_norm_lt_one i hpx).mul_left _


/--
[summable_entry4](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch5Entry4.lean)
-/
public abbrev summable_entry4 := @_root_.summable_entry4_path


/--
[summable_choose_shift](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch5Entry4.lean)
-/
@[path]
private lemma summable_choose_shift_path (N m : ℕ) (x : ℂ) (hx : ‖x‖ < 1) (hm : m ≤ N) :
  Summable (fun k : ℕ => (↑((k + N - m).choose N) : ℂ) * x ^ k) := by
  have hshift : ∀ k : ℕ, (↑((k + m + N - m).choose N) : ℂ) * x ^ (k + m)
    = x ^ m * ((↑((k + N).choose N) : ℂ) * x ^ k) := by
    intro k
    have heq : k + m + N - m = k + N := by omega
    rw [heq, pow_add]
    ring
  have hgsum := summable_choose_mul_geometric_of_norm_lt_one N (r := x) hx
  have hshifted : Summable (fun k : ℕ => (↑((k + m + N - m).choose N) : ℂ) * x ^ (k + m)) := by
    have h2 : (fun k : ℕ => (↑((k + m + N - m).choose N) : ℂ) * x ^ (k + m))
      = (fun k : ℕ => x ^ m * ((↑((k + N).choose N) : ℂ) * x ^ k)) :=
      funext hshift
    rw [h2]
    exact hgsum.mul_left _
  have htrans := (summable_nat_add_iff
    (f := fun k : ℕ => (↑((k + N - m).choose N) : ℂ) * x ^ k) m).mp
  apply htrans
  exact hshifted


/--
[summable_choose_shift](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch5Entry4.lean)
-/
public abbrev summable_choose_shift := @_root_.summable_choose_shift_path


/--
[tsum_choose_shift](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch5Entry4.lean)
-/
@[path]
private lemma tsum_choose_shift_path (N m : ℕ) (x : ℂ) (hx : ‖x‖ < 1) (hm : m ≤ N) :
  (∑' k : ℕ, (↑((k + N - m).choose N) : ℂ) * x ^ k)
    = x ^ m / (1 - x) ^ (N + 1) := by
  have hF : Summable (fun k : ℕ => (↑((k + N - m).choose N) : ℂ) * x ^ k) :=
    summable_choose_shift_path N m x hx hm
  have hvan : ∀ k ∈ Finset.range m,
    (↑((k + N - m).choose N) : ℂ) * x ^ k = 0 := by
    intro k hk
    have hkm : k + N - m < N := by
      have h1 := Finset.mem_range.mp hk
      omega
    rw [Nat.choose_eq_zero_of_lt hkm]
    simp
  have hshift : ∀ k : ℕ, (↑((k + m + N - m).choose N) : ℂ) * x ^ (k + m)
    = x ^ m * ((↑((k + N).choose N) : ℂ) * x ^ k) := by
    intro k
    have heq : k + m + N - m = k + N := by omega
    rw [heq, pow_add]
    ring
  have hgsum := summable_choose_mul_geometric_of_norm_lt_one N (r := x) hx
  have hval := tsum_choose_mul_geometric_of_norm_lt_one N (r := x) hx
  have hts : (∑' i : ℕ, (↑(((i + m) + N - m).choose N) : ℂ) * x ^ (i + m))
    = x ^ m * (∑' i : ℕ, (↑((i + N).choose N) : ℂ) * x ^ i) := by
    calc (∑' i : ℕ, (↑(((i + m) + N - m).choose N) : ℂ) * x ^ (i + m))
      = ∑' i : ℕ, x ^ m * ((↑((i + N).choose N) : ℂ) * x ^ i) :=
        tsum_congr (fun i => hshift i)
      _ = x ^ m * (∑' i : ℕ, (↑((i + N).choose N) : ℂ) * x ^ i) :=
        Summable.tsum_mul_left _ hgsum
  have hdecomp := Summable.sum_add_tsum_nat_add m hF
  rw [Finset.sum_eq_zero hvan, zero_add] at hdecomp
  rw [← hdecomp, hts, hval, mul_one_div]


/--
[tsum_choose_shift](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch5Entry4.lean)
-/
public abbrev tsum_choose_shift := @_root_.tsum_choose_shift_path


/--
[Part1Ch5Entry4](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch5Entry4.lean)
-/
@[path]
private lemma ramanujan_part1_ch5_entry4_path
-- given
  (p : ℂ)
  (hp : ‖p‖ < 1)
  (n : ℕ) :
-- imply
  p + 1 ≠ 0 ∧
    Summable (chapter5Entry4Term n p) ∧
    chapter5Psi n p / (p + 1) ^ (n + 1) =
      ∑' k : ℕ, chapter5Entry4Term n p k := by
-- proof
  have h1 : p + 1 ≠ 0 := by
    intro h
    have hp1 : p = -1 := by linear_combination h
    rw [hp1] at hp
    simp at hp
  have hx : ‖-p‖ < 1 := by rwa [norm_neg]
  have hs : Summable (chapter5Entry4Term n p) := summable_entry4_path n p hp
  refine ⟨h1, hs, ?_⟩
  cases n with
  | zero =>
    have hterm0 : ∀ k : ℕ, chapter5Entry4Term 0 p k = (-p) ^ k := by
      intro k
      simp [chapter5Entry4Term]
    have hts : (∑' k : ℕ, chapter5Entry4Term 0 p k) = (1 - (-p))⁻¹ := by
      calc (∑' k : ℕ, chapter5Entry4Term 0 p k)
        = ∑' k : ℕ, (-p) ^ k := tsum_congr hterm0
        _ = (1 - (-p))⁻¹ := tsum_geometric_of_norm_lt_one hx
    have hPsi0 : chapter5Psi 0 p = 1 := rfl
    have hexp : (p + 1) ^ (0 + 1) = p + 1 := pow_one _
    rw [hPsi0, hts, hexp]
    have hpp : (1 : ℂ) - (-p) = p + 1 := by ring
    rw [hpp, one_div]
  | succ n =>
    have hPsi : chapter5Psi (n + 1) p
      = ∑ m ∈ Finset.range (n + 1),
        (↑(eulerianNumber (n + 1) m) : ℂ) * (-p) ^ m := rfl
    have hW : ∀ k : ℕ, (↑k + 1 : ℂ) ^ (n + 1)
      = ∑ m ∈ Finset.range (n + 1),
        (↑(eulerianNumber (n + 1) m) : ℂ)
          * (↑((k + (n + 1) - m).choose (n + 1)) : ℂ) :=
      fun k => worpitzky_path n k
    have hterm : ∀ k : ℕ, chapter5Entry4Term (n + 1) p k
      = ∑ m ∈ Finset.range (n + 1),
        (↑(eulerianNumber (n + 1) m) : ℂ)
          * ((↑((k + (n + 1) - m).choose (n + 1)) : ℂ) * (-p) ^ k) := by
      intro k
      have hw := hW k
      show (↑k + 1 : ℂ) ^ (n + 1) * (-p) ^ k = _
      calc (↑k + 1 : ℂ) ^ (n + 1) * (-p) ^ k
        = (∑ m ∈ Finset.range (n + 1),
          (↑(eulerianNumber (n + 1) m) : ℂ)
            * (↑((k + (n + 1) - m).choose (n + 1)) : ℂ)) * (-p) ^ k := by
              rw [hw]
        _ = ∑ m ∈ Finset.range (n + 1),
          (↑(eulerianNumber (n + 1) m) : ℂ)
            * ((↑((k + (n + 1) - m).choose (n + 1)) : ℂ) * (-p) ^ k) := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl (fun m hm => by ring)
    have hsub : ∀ m ∈ Finset.range (n + 1),
      Summable (fun k : ℕ => (↑(eulerianNumber (n + 1) m) : ℂ)
        * ((↑((k + (n + 1) - m).choose (n + 1)) : ℂ) * (-p) ^ k)) := by
      intro m hm
      have hmle : m ≤ n + 1 := by
        have hmem := Finset.mem_range.mp hm
        omega
      exact (summable_choose_shift_path (n + 1) m (-p) hx hmle).mul_left _
    have hsum1 : (∑' k : ℕ, chapter5Entry4Term (n + 1) p k)
      = ∑ m ∈ Finset.range (n + 1),
        (↑(eulerianNumber (n + 1) m) : ℂ)
          * (∑' k : ℕ, (↑((k + (n + 1) - m).choose (n + 1)) : ℂ) * (-p) ^ k) := by
      have hfun : (fun k : ℕ => chapter5Entry4Term (n + 1) p k)
        = (fun k : ℕ => ∑ m ∈ Finset.range (n + 1),
          (↑(eulerianNumber (n + 1) m) : ℂ)
            * ((↑((k + (n + 1) - m).choose (n + 1)) : ℂ) * (-p) ^ k)) :=
        funext hterm
      rw [hfun]
      calc (∑' k : ℕ, ∑ m ∈ Finset.range (n + 1),
        (↑(eulerianNumber (n + 1) m) : ℂ)
          * ((↑((k + (n + 1) - m).choose (n + 1)) : ℂ) * (-p) ^ k))
        = ∑ m ∈ Finset.range (n + 1), ∑' k : ℕ,
          (↑(eulerianNumber (n + 1) m) : ℂ)
            * ((↑((k + (n + 1) - m).choose (n + 1)) : ℂ) * (-p) ^ k) :=
          Summable.tsum_finsetSum hsub
        _ = ∑ m ∈ Finset.range (n + 1),
          (↑(eulerianNumber (n + 1) m) : ℂ)
            * (∑' k : ℕ, (↑((k + (n + 1) - m).choose (n + 1)) : ℂ) * (-p) ^ k) := by
              apply Finset.sum_congr rfl
              intro m hm
              have hmle : m ≤ n + 1 := by
                have hmem := Finset.mem_range.mp hm
                omega
              exact Summable.tsum_mul_left _
                (summable_choose_shift_path (n + 1) m (-p) hx hmle)
    have hval2 : ∀ m ∈ Finset.range (n + 1),
      (↑(eulerianNumber (n + 1) m) : ℂ)
        * (∑' k : ℕ, (↑((k + (n + 1) - m).choose (n + 1)) : ℂ) * (-p) ^ k)
      = ((↑(eulerianNumber (n + 1) m) : ℂ) * (-p) ^ m) / (1 - (-p)) ^ (n + 1 + 1) := by
      intro m hm
      have hmle : m ≤ n + 1 := by
        have hmem := Finset.mem_range.mp hm
        omega
      rw [tsum_choose_shift_path (n + 1) m (-p) hx hmle]
      ring
    have hsum2 : (∑' k : ℕ, chapter5Entry4Term (n + 1) p k)
      = (∑ m ∈ Finset.range (n + 1),
        (↑(eulerianNumber (n + 1) m) : ℂ) * (-p) ^ m)
        / (1 - (-p)) ^ (n + 1 + 1) := by
      calc (∑' k : ℕ, chapter5Entry4Term (n + 1) p k)
        = ∑ m ∈ Finset.range (n + 1),
          (↑(eulerianNumber (n + 1) m) : ℂ)
            * (∑' k : ℕ, (↑((k + (n + 1) - m).choose (n + 1)) : ℂ) * (-p) ^ k) := hsum1
        _ = ∑ m ∈ Finset.range (n + 1),
          ((↑(eulerianNumber (n + 1) m) : ℂ) * (-p) ^ m)
            / (1 - (-p)) ^ (n + 1 + 1) :=
          Finset.sum_congr rfl hval2
        _ = (∑ m ∈ Finset.range (n + 1),
          (↑(eulerianNumber (n + 1) m) : ℂ) * (-p) ^ m)
          / (1 - (-p)) ^ (n + 1 + 1) :=
            (Finset.sum_div _ _ _).symm
    rw [hPsi, hsum2]
    have hpp : (1 : ℂ) - (-p) = p + 1 := by ring
    rw [hpp]


-- created on 2026-10-10
-- updated on 2026-12-30