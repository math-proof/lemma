module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Lemma.Nat.SatisfiesExchangeCondition.of.SignChangeExchangeHyp
public import Theorem.Nat.Any_And_EqAdd1AndEqAdd1.of.Gt.EqAdd_1OrEqAdd1.Eq0
open CoxeterGroup CoxeterExchange Nat


/--
[exchange_implies_deletion](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/ExchangeConditionProof.lean)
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
  SatisfiesDeletionCondition M S :=
-- proof
  deletion_of_exchange (SatisfiesExchangeCondition.of.SignChangeExchangeHyp h)

/--
[exchange_implies_corollary](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/ExchangeConditionProof.lean)
-/
@[path]
private lemma exchange_implies_corollary
  [DecidableEq B]
  [Fintype B]
  [Group W]
  {M : CoxeterMatrix B}
  {S : CoxeterSystem M W}
-- given
  (h : SignChangeExchangeHyp M S) :
-- imply
  ExchangeCorollary M S :=
-- proof
  corollary_of_exchange (SatisfiesExchangeCondition.of.SignChangeExchangeHyp h)

/--
[exchange_implies_both](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/ExchangeConditionProof.lean)
-/
@[path]
private lemma exchange_implies_both
  [DecidableEq B]
  [Fintype B]
  [Group W]
  {M : CoxeterMatrix B}
  {S : CoxeterSystem M W}
-- given
  (h : SignChangeExchangeHyp M S) :
-- imply
  SatisfiesDeletionCondition M S ∧ ExchangeCorollary M S := by
-- proof
  have h_ex := SatisfiesExchangeCondition.of.SignChangeExchangeHyp h
  exact ⟨deletion_of_exchange h_ex, corollary_of_exchange h_ex⟩


-- created on 2026-10-24
-- updated on 2026-12-29
