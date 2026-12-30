module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Theorem.Analysis.SpecialFunctions.Part1Ch7Entry8
open Ramanujan.Part1Ch7.Entry8
open scoped Nat Real BigOperators Interval Polynomial
open Filter Finset Complex Topology
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[eval₂_bernoulli_shift](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch7Entry8.lean)
-/
@[path]
private lemma main (n : ℕ) (x : ℂ) :
  (Polynomial.bernoulli n).eval₂ (algebraMap ℚ ℂ) (x + 1) =
    (Polynomial.bernoulli n).eval₂ (algebraMap ℚ ℂ) x + (n : ℂ) * x ^ (n - 1) :=
  eval₂_bernoulli_shift n x


/--
[eval₂_bernoulli_shift](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch7Entry8.lean)
-/
public abbrev eval₂_bernoulli_shift_eq := @_root_.main


/--
[eval₂_bernoulli_expand](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch7Entry8.lean)
-/
@[path]
private lemma eval₂_bernoulli_expand_eq_path (n : ℕ) (x : ℂ) :
  (Polynomial.bernoulli n).eval₂ (algebraMap ℚ ℂ) x =
    ∑ k < (n + 1),
      ((n.choose k : ℕ) : ℂ) * ((bernoulli k : ℚ) : ℂ) * x ^ (n - k) := by
  rw [Nat.Iio_eq_range]
  exact eval₂_bernoulli_expand n x


/--
[eval₂_bernoulli_expand](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch7Entry8.lean)
-/
public abbrev eval₂_bernoulli_expand_eq := @_root_.eval₂_bernoulli_expand_eq_path


/--
[eval₂_bernoulli_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch7Entry8.lean)
-/
@[path]
private lemma eval₂_bernoulli_one_eq_path (n : ℕ) (hn : n ≠ 1) :
  (Polynomial.bernoulli n).eval₂ (algebraMap ℚ ℂ) 1 = ((bernoulli n : ℚ) : ℂ) :=
  eval₂_bernoulli_one n hn


/--
[eval₂_bernoulli_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch7Entry8.lean)
-/
public abbrev eval₂_bernoulli_one_eq := @_root_.eval₂_bernoulli_one_eq_path


/--
[Part1Ch7Entry8](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch7Entry8.lean)
-/
@[path]
private lemma ramanujan_part1_ch7_entry8_eq_path
-- given
  (r : ℕ)
  (hr : 0 < r)
  (x : ℂ) :
-- imply
  ((Polynomial.bernoulli (r + 1)).eval₂ (algebraMap ℚ ℂ) (x + 1) -
    (Polynomial.bernoulli (r + 1)).eval₂ (algebraMap ℚ ℂ) 1) / (r + 1 : ℂ) =
  (∑ k < (r + 1),
      ((r + 1).choose k : ℂ) * (bernoulli k : ℂ) * x ^ (r + 1 - k)) /
      (r + 1 : ℂ) + x ^ r := by
-- proof
  rw [Nat.Iio_eq_range]
  exact ramanujan_part1_ch7_entry8 r hr x


-- created on 2026-10-10
-- updated on 2026-12-30