module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.GeneralizedFibonacciPolynomial
open MetaMathlibExt
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[generalizedFibonacciPolynomial_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/GeneralizedFibonacciPolynomial.lean)
-/
@[path]
private lemma main
  {p0 p1 d g : Polynomial ℤ} :
-- imply
  generalizedFibonacciPolynomial p0 p1 d g 0 = p0 :=
-- proof
  rfl


/--
[generalizedFibonacciPolynomial_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/GeneralizedFibonacciPolynomial.lean)
-/
public abbrev MetaMathlibExt.generalizedFibonacciPolynomial_zero := @_root_.main


/--
[generalizedFibonacciPolynomial_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/GeneralizedFibonacciPolynomial.lean)
-/
@[path]
private lemma generalizedFibonacciPolynomial_one_path
  {p0 p1 d g : Polynomial ℤ} :
-- imply
  generalizedFibonacciPolynomial p0 p1 d g 1 = p1 :=
-- proof
  rfl


/--
[generalizedFibonacciPolynomial_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/GeneralizedFibonacciPolynomial.lean)
-/
public abbrev MetaMathlibExt.generalizedFibonacciPolynomial_one := @_root_.generalizedFibonacciPolynomial_one_path


/--
[generalizedFibonacciPolynomial_add_two](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/GeneralizedFibonacciPolynomial.lean)
-/
@[path]
private lemma generalizedFibonacciPolynomial_add_two_path
  {p0 p1 d g : Polynomial ℤ}
  {n : ℕ} :
-- imply
  generalizedFibonacciPolynomial p0 p1 d g (n + 2) =
      d * generalizedFibonacciPolynomial p0 p1 d g (n + 1) +
        g * generalizedFibonacciPolynomial p0 p1 d g n :=
-- proof
  rfl


-- created on 2026-10-20
-- updated on 2026-12-30