module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.PrimeCounting.ResidueClass
open Nat
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[primeCountingMod_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PrimeCounting/ResidueClass.lean)
-/
@[path]
private lemma main
  {X a : ℕ} :
-- imply
  primeCountingMod X 1 a = Nat.primeCounting X := by
-- proof
  unfold primeCountingMod
  have hfilter : (X.primesLE.filter fun p => p ≡ a [MOD 1]) = X.primesLE := by
    apply Finset.filter_true_of_mem
    intro p _
    simp [Nat.ModEq, Nat.mod_one]
  rw [hfilter, Nat.primesLE_card_eq_primeCounting]


/--
[primeCountingMod_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PrimeCounting/ResidueClass.lean)
-/
public abbrev Nat.primeCountingMod_one := @_root_.main



/--
[primeCountingMod_eq_card_filter_range](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/PrimeCounting/ResidueClass.lean)
-/
@[path]
private lemma primeCountingMod_eq_card_filter_range_path
  {n q a : ℕ} :
-- imply
  primeCountingMod n q a
    = ((Finset.range (n + 1)).filter
    fun p => Nat.Prime p ∧ Nat.ModEq q p a).card := by
-- proof
  unfold Nat.primeCountingMod
  rw [Nat.primesLE_eq_filter_range, Finset.filter_filter]


-- created on 2026-10-20
-- updated on 2026-12-30