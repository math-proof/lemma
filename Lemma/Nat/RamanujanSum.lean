module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.RamanujanSum
open MetaMathlibExt
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[ramanujanSum_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/RamanujanSum.lean)
-/
@[path]
private lemma main
  {n : ℕ} [NeZero n] :
-- imply
  ramanujanSum n 0 = Nat.totient n := by
-- proof
  simp [ramanujanSum, ZMod.card_units_eq_totient]


/--
[ramanujanSum_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/RamanujanSum.lean)
-/
public abbrev MetaMathlibExt.ramanujanSum_zero := @_root_.main


/--
[ramanujanSum_modulus_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/RamanujanSum.lean)
-/
@[path]
private lemma ramanujanSum_modulus_one_path
  {t : ℤ} :
-- imply
  ramanujanSum 1 t = 1 := by
-- proof
  have ht : (t : ZMod 1) = 0 := Subsingleton.elim _ _
  simp [ramanujanSum, ht]


/--
[ramanujanSum_modulus_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/RamanujanSum.lean)
-/
public abbrev MetaMathlibExt.ramanujanSum_modulus_one := @_root_.ramanujanSum_modulus_one_path


/--
[ramanujanSum_add_mul_modulus](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/RamanujanSum.lean)
-/
@[path]
private lemma ramanujanSum_add_mul_modulus_path
  {n : ℕ} [NeZero n]
  {t k : ℤ} :
-- imply
  ramanujanSum n (t + k * n) = ramanujanSum n t := by
-- proof
  simp [ramanujanSum]


-- created on 2026-10-20
-- updated on 2026-12-30