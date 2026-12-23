module
public import Initialize.Tactic.Attr.Basic
public import Theorem.List.Any_And_Eq_WordProd.of.Eq_WordProd.IsReduced.BruhatLE.ReducedSublistProperty.StrongExchangeCondition
open CoxeterBruhat


/--
[bruhat_chain_property_unconditional](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/BruhatChainUnconditional.lean)
-/
@[path]
private lemma main
  [DecidableEq B]
  [Fintype B]
  {M : CoxeterMatrix B}
  {v w : M.Group}
-- given
  (h₀ : StrongExchangeCondition M.toCoxeterSystem)
  (h₁ : ReducedSublistProperty M.toCoxeterSystem)
  (h₂ : BruhatLT M.toCoxeterSystem v w) :
-- imply
  ∃ (n : ℕ) (f : Fin (n + 2) → M.Group), f ⟨0, by omega⟩ = v ∧ f ⟨n + 1, by omega⟩ = w ∧ ∀ i : Fin (n + 1), BruhatLT M.toCoxeterSystem (f ⟨i.val, by omega⟩) (f ⟨i.val + 1, by omega⟩) ∧ M.toCoxeterSystem.length (f ⟨i.val, by omega⟩) + 1 = M.toCoxeterSystem.length (f ⟨i.val + 1, by omega⟩) :=
-- proof
  bruhat_chain_property h₀ h₁ (strongExchangeForBruhat_of_strongExchangeCondition h₀) h₂


-- created on 2026-10-23
-- updated on 2026-12-23
