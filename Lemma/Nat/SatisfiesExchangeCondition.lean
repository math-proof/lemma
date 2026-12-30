module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Structure.v1.Atlas.Buildings.code.CoxeterGroup.ExchangeConditionGenuine
open Finset BigOperators CoxeterExchangeGenuine
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[exchange_from_bridge](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/ExchangeConditionGenuine.lean)
-/
@[path]
private lemma main
  [DecidableEq B]
  [Fintype B]
  [Group W]
  {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W}
  {bridge : GeometricBridgeHyp M cs} :
-- imply
  CoxeterExchange.SatisfiesExchangeCondition M cs := by
-- proof
  intro word s hred hlen
  exact bridge.sign_change_exchange word s hred
    (bridge.length_decrease_negative word s hred hlen)


/--
[exchange_from_bridge](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/ExchangeConditionGenuine.lean)
-/
public abbrev CoxeterExchangeGenuine.exchange_from_bridge := @_root_.main


/--
[bilinForm_neg_left](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/ExchangeConditionGenuine.lean)
-/
@[path]
private lemma bilinForm_neg_left_path
  [DecidableEq B]
  [Fintype B]
  {M : CoxeterMatrix B}
  {v w : B → ℝ} :
-- imply
  CoxeterGroup.bilinForm M (-v) w = -CoxeterGroup.bilinForm M v w := by
-- proof
  have : -v = (-1 : ℝ) • v := by ext x; simp
  rw [this, CoxeterGroup.bilinForm_smul_left]
  ring


/--
[bilinForm_neg_left](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/ExchangeConditionGenuine.lean)
-/
public abbrev bilinForm_neg_left := @_root_.bilinForm_neg_left_path



/--
[e_self_coord_positive](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/ExchangeConditionGenuine.lean)
-/
@[path]
private lemma e_self_coord_positive_path
  [DecidableEq B]
  [Fintype B]
  {s : B} :
-- imply
  CoxeterGroup.e s s > 0 := by
-- proof
  simp [CoxeterGroup.e]


/--
[e_self_coord_positive](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/ExchangeConditionGenuine.lean)
-/
public abbrev CoxeterExchangeGenuine.e_self_coord_positive := @_root_.e_self_coord_positive_path



/--
[exists_sign_change](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/ExchangeConditionGenuine.lean)
-/
@[path]
private lemma exists_sign_change_path
  [DecidableEq B]
  [Fintype B]
  {f : ℕ → ℝ}
  {n : ℕ}
-- given
  (_ : 0 < n)
  (hf0 : f 0 > 0)
  (hfn : f n < 0) :
-- imply
  ∃ k, k < n ∧ f k ≥ 0 ∧ f (k + 1) < 0 := by
-- proof
  by_contra h
  push Not at h
  have : ∀ k, k ≤ n → f k ≥ 0 := by
    intro k hk
    induction k with
    | zero => linarith
    | succ m ih =>
      exact h m (by omega) (ih (by omega))
  linarith [this n le_rfl]


/--
[exists_sign_change](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/ExchangeConditionGenuine.lean)
-/
public abbrev CoxeterExchangeGenuine.exists_sign_change := @_root_.exists_sign_change_path



/--
[exists_sign_change'](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/ExchangeConditionGenuine.lean)
-/
@[path]
private lemma exists_sign_change'_path
  [DecidableEq B]
  [Fintype B]
  {f : ℕ → ℝ}
  {n : ℕ}
-- given
  (_ : 0 < n)
  (hf0 : f 0 > 0)
  (hfn : f n ≤ 0) :
-- imply
  ∃ k, k < n ∧ f k > 0 ∧ f (k + 1) ≤ 0 := by
-- proof
  by_contra h
  push Not at h
  have : ∀ k, k ≤ n → f k > 0 := by
    intro k hk
    induction k with
    | zero => exact hf0
    | succ m ih =>
      exact h m (by omega) (ih (by omega))
  linarith [this n le_rfl]


-- created on 2026-10-24
-- updated on 2026-12-30