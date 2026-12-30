module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.ArithmeticFunction.SigmaR
open ArithmeticFunction
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[sigmaR_apply](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/ArithmeticFunction/SigmaR.lean)
-/
@[path]
private lemma main
  {n : ℕ}
  {s : ℂ} :
-- imply
  sigmaR s n = ∑ d ∈ n.divisors, (d : ℂ) ^ s := by
-- proof
  rfl


/--
[sigmaR_apply](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/ArithmeticFunction/SigmaR.lean)
-/
public abbrev ArithmeticFunction.sigmaR_apply := @_root_.main



/--
[sigmaR_apply_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/ArithmeticFunction/SigmaR.lean)
-/
@[path]
private lemma sigmaR_apply_one_path
  {s : ℂ} :
-- imply
  sigmaR s 1 = 1 := by
-- proof
  simp [main]


/--
[sigmaR_apply_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/ArithmeticFunction/SigmaR.lean)
-/
public abbrev ArithmeticFunction.sigmaR_apply_one := @_root_.sigmaR_apply_one_path



/--
[sigmaR_zero_apply](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/ArithmeticFunction/SigmaR.lean)
-/
@[path]
private lemma sigmaR_zero_apply_path
  {n : ℕ} :
-- imply
  sigmaR 0 n = (n.divisors.card : ℂ) := by
-- proof
  simp [main]


/--
[sigmaR_zero_apply](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/ArithmeticFunction/SigmaR.lean)
-/
public abbrev ArithmeticFunction.sigmaR_zero_apply := @_root_.sigmaR_zero_apply_path



/--
[sigmaR_natCast_apply](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/ArithmeticFunction/SigmaR.lean)
-/
@[path]
private lemma sigmaR_natCast_apply_path
  {k n : ℕ} :
-- imply
  sigmaR (k : ℂ) n = (sigma k n : ℂ) := by
-- proof
  simp [main, sigma_apply, Complex.cpow_natCast]


-- created on 2026-10-20
-- updated on 2026-12-30