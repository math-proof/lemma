module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.Combinatorics.Enumerative.TotienomialCoefficient
open MetaMathlibExt
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[generalizedFactorial_pos](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/TotienomialCoefficient.lean)
-/
@[path]
private lemma main
  {f : ℕ → ℕ}
  {n : ℕ}
-- given
  (hf : IsPositiveSequence f) :
-- imply
  0 < generalizedFactorial f n := by
-- proof
  apply Finset.prod_pos
  intro i hi
  exact hf i (Finset.mem_Icc.mp hi).1


/--
[generalizedFactorial_pos](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/TotienomialCoefficient.lean)
-/
public abbrev MetaMathlibExt.generalizedFactorial_pos := @_root_.main


/--
[generalizedBinomialCoefficient_mul_denominator](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/TotienomialCoefficient.lean)
-/
@[path]
private lemma generalizedBinomialCoefficient_mul_denominator_path
  {f : ℕ → ℕ}
  {n m : ℕ}
-- given
  (hf : IsPositiveSequence f) :
-- imply
  generalizedBinomialCoefficient f n m *
        ((generalizedFactorial f n : ℚ) * (generalizedFactorial f m : ℚ)) =
      generalizedFactorial f (n + m) := by
-- proof
  apply div_mul_cancel₀
  exact mul_ne_zero
    (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (main hf n)))
    (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (main hf m)))


-- created on 2026-10-20
-- updated on 2026-12-30