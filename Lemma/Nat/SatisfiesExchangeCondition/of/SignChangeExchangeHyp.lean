module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.Buildings.code.CoxeterGroup.ExchangeConditionWiring
open CoxeterGroup CoxeterExchange CoxeterExchangeGenuine


/--
[exchange_condition_from_neg_of_descent](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/ExchangeConditionGenuine.lean)
-/
@[path]
private lemma main
  [DecidableEq B]
  [Fintype B]
  [Group W]
  {M : CoxeterMatrix B}
  {S : CoxeterSystem M W}
-- given
  (h : SignChangeExchangeHyp M S) :
-- imply
  SatisfiesExchangeCondition M S := by
-- proof
  intro word s h_red h_len
  exact h word s h_red (neg_of_descent M S word s h_red h_len)


-- created on 2026-10-24
-- updated on 2026-12-29
