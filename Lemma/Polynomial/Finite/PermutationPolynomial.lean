module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.FieldTheory.Finite.PermutationPolynomial
open Polynomial
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[isKComplete_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/FieldTheory/Finite/PermutationPolynomial.lean)
-/
@[path]
private lemma main
  [Field F] [Finite F]
  {f : Polynomial F}
  {k : ℕ} :
-- imply
  IsKComplete f k ↔ ∀ i : ℕ, i ≤ k →
      Function.Bijective fun x =>
        (f + Polynomial.C (i : F) * Polynomial.X).eval x :=
-- proof
  Iff.rfl


/--
[isKComplete_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/FieldTheory/Finite/PermutationPolynomial.lean)
-/
public abbrev Polynomial.isKComplete_iff := @_root_.main



/--
[isKComplete_mono](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/FieldTheory/Finite/PermutationPolynomial.lean)
-/
@[path]
private lemma isKComplete_mono_path
  [Field F] [Finite F]
  {f : Polynomial F}
  {j k : ℕ}
-- given
  (h : IsKComplete f k)
  (hle : j ≤ k) :
-- imply
  IsKComplete f j :=
-- proof
  fun i hi => h i (le_trans hi hle)


/--
[isKComplete_mono](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/FieldTheory/Finite/PermutationPolynomial.lean)
-/
public abbrev Polynomial.isKComplete_mono := @_root_.isKComplete_mono_path



/--
[isKComplete_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/FieldTheory/Finite/PermutationPolynomial.lean)
-/
@[path]
private lemma isKComplete_zero_path
  [Field F] [Finite F]
  {f : Polynomial F} :
-- imply
  IsKComplete f 0 ↔ IsPermutationPolynomial f := by
-- proof
  constructor
  · intro h
    have h0 := h 0 le_rfl
    simpa using h0
  · intro h i hi
    have hi0 : i = 0 := Nat.le_zero.mp hi
    subst hi0
    simpa using h


/--
[isKComplete_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/FieldTheory/Finite/PermutationPolynomial.lean)
-/
public abbrev Polynomial.isKComplete_zero := @_root_.isKComplete_zero_path



/--
[isKComplete_succ_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/FieldTheory/Finite/PermutationPolynomial.lean)
-/
@[path]
private lemma isKComplete_succ_iff_path
  [Field F] [Finite F]
  {f : Polynomial F}
  {k : ℕ} :
-- imply
  IsKComplete f (k + 1) ↔ IsKComplete f k ∧
      IsPermutationPolynomial
        (f + Polynomial.C ((k + 1 : ℕ) : F) * Polynomial.X) := by
-- proof
  constructor
  · intro h
    exact ⟨fun i hi => h i (le_trans hi (Nat.le_succ k)), h (k + 1) le_rfl⟩
  · intro h i hi
    obtain rfl | hlt := eq_or_lt_of_le hi
    · exact h.2
    · exact h.1 i (Nat.le_of_lt_add_one hlt)


/--
[isKComplete_succ_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/FieldTheory/Finite/PermutationPolynomial.lean)
-/
public abbrev Polynomial.isKComplete_succ_iff := @_root_.isKComplete_succ_iff_path



/--
[isKComplete_self](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/FieldTheory/Finite/PermutationPolynomial.lean)
-/
@[path]
private lemma isKComplete_self_path
  [Field F] [Finite F]
  {f : Polynomial F}
  {k : ℕ}
-- given
  (h : IsKComplete f k) :
-- imply
  IsPermutationPolynomial f := by
-- proof
  have h0 := h 0 (Nat.zero_le k)
  simpa using h0


-- created on 2026-10-20
-- updated on 2026-12-30