module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Instance.NumberTheory.FunctionField.AdeleRing
open scoped RestrictedProduct
open FunctionFieldAdeleRing
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[ext](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/FunctionField/AdeleRing.lean)
-/
@[path]
private lemma main
  [Field F]
  {O : P → ValuationSubring F}
  {a b : FunctionFieldAdeleRing F P O}
-- given
  (h : ∀ p, a p = b p) :
-- imply
  a = b :=
-- proof
  Subtype.ext <| funext h


/--
[ext](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/FunctionField/AdeleRing.lean)
-/
public abbrev FunctionFieldAdeleRing.ext := @_root_.main


/--
[mem_valuationSubring_cofinitely](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/FunctionField/AdeleRing.lean)
-/
@[path]
private lemma mem_valuationSubring_cofinitely_path
  [Field F]
  {O : P → ValuationSubring F}
  {a : FunctionFieldAdeleRing F P O} :
-- imply
  ∀ᶠ p in Filter.cofinite, a p ∈ O p :=
-- proof
  a.2


-- created on 2026-10-20
-- updated on 2026-12-30