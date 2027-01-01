module
public import Initialize.Tactic.Attr.Basic
public import Structure.v1.Atlas.Buildings.code.CoxeterGroup.StrongExchangeProof
open CoxeterBruhat
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[exchange_length_analysis](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/StrongExchangeProof.lean)
-/
@[path]
private lemma main
  [Group W]
  {M : CoxeterMatrix B}
  {h₀ : CoxeterSystem M W}
  {v w : W}
  {i : B}
-- given
  (h₁ : h₀.length v + 1 = h₀.length w)
  (h₂ : ¬h₀.IsRightDescent v i)
  (h₃ : h₀.IsRightDescent w i) :
-- imply
  h₀.length (w * h₀.simple i) = h₀.length v ∧ h₀.length (v * h₀.simple i) = h₀.length w := by
-- proof
  constructor
  · rcases h₀.length_mul_simple w i with h | h
    · exfalso; exact not_lt.mpr (by omega) h₃
    · omega
  · rcases h₀.length_mul_simple v i with h | h
    · omega
    · exfalso; exact h₂ (by unfold CoxeterSystem.IsRightDescent; omega)


/--
[exchange_length_analysis](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/StrongExchangeProof.lean)
-/
public abbrev CoxeterBruhat.exchange_length_analysis := @_root_.main



/--
[strong_exchange_of_reflection_id](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/StrongExchangeProof.lean)
-/
@[path]
private lemma strong_exchange_of_reflection_id_path
  [Group W]
  {M : CoxeterMatrix B}
  {h₀ : CoxeterSystem M W}
-- given
  (h₄ : ReflectionIdentificationHyp h₀) :
-- imply
  StrongExchangeForBruhat h₀ := by
-- proof
  intro v w t ht hvt h₁ i h₂ h₃
  have := h₄.identify v w t ht hvt h₁ i h₂ h₃
  rwa [this] at hvt


-- created on 2026-10-24
-- updated on 2027-01-01