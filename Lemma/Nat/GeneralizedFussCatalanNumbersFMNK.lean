module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.GeneralizedFussCatalanNumbersFMNK
open MetaMathlibExt
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[generalizedFussCatalanNumber_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/GeneralizedFussCatalanNumbersFMNK.lean)
-/
@[path]
private lemma main
  {m n k : ℕ} :
-- imply
  generalizedFussCatalanNumber m n k =
      k * Nat.choose (m * n + k) n / (m * n + k) :=
-- proof
  rfl


/--
[generalizedFussCatalanNumber_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/GeneralizedFussCatalanNumbersFMNK.lean)
-/
public abbrev MetaMathlibExt.generalizedFussCatalanNumber_eq := @_root_.main


/--
[generalizedFussCatalanNumber_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/GeneralizedFussCatalanNumbersFMNK.lean)
-/
@[path]
private lemma generalizedFussCatalanNumber_one_path
  {m k : ℕ} :
-- imply
  generalizedFussCatalanNumber m 1 k = k := by
-- proof
  unfold generalizedFussCatalanNumber
  have hmk : m * 1 + k = m + k := by omega
  rw [hmk, Nat.choose_one_right]
  by_cases h : m + k = 0
  · have hk : k = 0 := by omega
    simp [hk]
  · have hpos : 0 < m + k := by omega
    exact Nat.mul_div_cancel k hpos


-- created on 2026-10-20
-- updated on 2026-12-30