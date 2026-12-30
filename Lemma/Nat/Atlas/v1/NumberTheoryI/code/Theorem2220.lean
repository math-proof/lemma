module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.NumberTheoryI.code.Theorem2220
open NumberField RayClassField GlobalCFT DirichletDensity
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[allLValuesNonzero_iff_orders_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Theorem2220.lean)
-/
@[path]
private lemma main
  {K : Type u}
  [Field K]
  [NumberField K]
  {K : Type u}
  [Field K]
  [NumberField K]
  {𝔪 : Modulus K}
  {𝒞 : Subgroup (FracIdealsCoprime K 𝔪)} :
-- imply
  AllLValuesNonzero K 𝔪 𝒞 ↔ ∀ χ : PrimitiveCharsContaining K 𝔪 𝒞, ¬GlobalCFT.isPrincipalPrimitive K 𝔪 𝒞 χ → GlobalCFT.orderOfVanishingPrimitive K 𝔪 𝒞 χ = 0 :=
-- proof
  Iff.rfl


/--
[allLValuesNonzero_iff_orders_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Theorem2220.lean)
-/
public abbrev DirichletDensity.allLValuesNonzero_iff_orders_zero := @_root_.main


/--
[allLValuesNonzero_iff_sumOrders_eq_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Theorem2220.lean)
-/
@[path]
private lemma allLValuesNonzero_iff_sumOrders_eq_zero_path
  {K : Type u}
  [Field K]
  [NumberField K]
  {K : Type u}
  [Field K]
  [NumberField K]
  {𝔪 : Modulus K}
  {𝒞 : Subgroup (FracIdealsCoprime K 𝔪)}
-- given
  (h_cong : IsCongruenceSubgroup K 𝔪 𝒞) :
-- imply
  AllLValuesNonzero K 𝔪 𝒞 ↔ sumOrdersNonprincipal K 𝔪 𝒞 h_cong = 0 := by
-- proof
  rw [main]
  unfold sumOrdersNonprincipal
  simp only [Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies]
  constructor
  · intro h χ
    split_ifs with hp
    · rfl
    · exact h χ hp
  · intro h χ hχ
    have := h χ
    simp only [hχ, ↓reduceIte] at this
    exact this


/--
[allLValuesNonzero_iff_sumOrders_eq_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Theorem2220.lean)
-/
public abbrev DirichletDensity.allLValuesNonzero_iff_sumOrders_eq_zero := @_root_.allLValuesNonzero_iff_sumOrders_eq_zero_path


/--
[dirichlet_density_congruence_subgroup](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Theorem2220.lean)
-/
@[path]
private lemma dirichlet_density_congruence_subgroup_path
  {K : Type u}
  [Field K]
  [NumberField K]
  {K : Type u}
  [Field K]
  [NumberField K]
  {𝔪 : Modulus K}
  {𝒞 : Subgroup (FracIdealsCoprime K 𝔪)}
  {n : ℕ}
-- given
  (h_cong : IsCongruenceSubgroup K 𝔪 𝒞)
  (hn : 𝒞.index = n)
  (hn_pos : 0 < n) :
-- imply
  (AllLValuesNonzero K 𝔪 𝒞 → dirichletDensityCongruence K 𝔪 𝒞 h_cong = 1 / (n : ℚ)) ∧ (¬ AllLValuesNonzero K 𝔪 𝒞 → dirichletDensityCongruence K 𝔪 𝒞 h_cong = 0) :=
-- proof
  GlobalCFT.theorem_22_20 K 𝔪 𝒞 h_cong n hn hn_pos


-- created on 2026-10-23
-- updated on 2026-12-30