module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.IntroductionToPartialDifferentialEquations.code.CM12.MinkowskiVectors
open Matrix MinkowskiVectors
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[lorentz_preserves_inner](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/IntroductionToPartialDifferentialEquations/code/CM12/MinkowskiVectors.lean)
-/
@[path]
private lemma main
  {n : ℕ}
  {Λ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {X Y : Fin (n + 1) → ℝ}
-- given
  (hΛ : IsLorentzTransformation n Λ) :
-- imply
  minkowskiInner n (Λ *ᵥ X) (Λ *ᵥ Y) = minkowskiInner n X Y := by
-- proof
  simp only [minkowskiInner]
  rw [mulVec_mulVec]
  rw [dotProduct_mulVec (Λ *ᵥ X) (minkowskiMetric n * Λ) Y]
  rw [vecMul_mulVec Λ (minkowskiMetric n * Λ) X]
  rw [← Matrix.mul_assoc, hΛ]
  rw [← dotProduct_mulVec]


/--
[lorentz_preserves_inner](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/IntroductionToPartialDifferentialEquations/code/CM12/MinkowskiVectors.lean)
-/
public abbrev MinkowskiVectors.lorentz_preserves_inner := @_root_.main



/--
[lorentz_preserves_timelike](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/IntroductionToPartialDifferentialEquations/code/CM12/MinkowskiVectors.lean)
-/
@[path]
private lemma lorentz_preserves_timelike_path
  {n : ℕ}
  {Λ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {X : Fin (n + 1) → ℝ}
-- given
  (hΛ : IsLorentzTransformation n Λ)
  (hX : IsTimelike n X) :
-- imply
  IsTimelike n (Λ *ᵥ X) := by
-- proof
  unfold IsTimelike at *
  rwa [main hΛ]


/--
[lorentz_preserves_timelike](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/IntroductionToPartialDifferentialEquations/code/CM12/MinkowskiVectors.lean)
-/
public abbrev MinkowskiVectors.lorentz_preserves_timelike := @_root_.lorentz_preserves_timelike_path



/--
[lorentz_preserves_spacelike](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/IntroductionToPartialDifferentialEquations/code/CM12/MinkowskiVectors.lean)
-/
@[path]
private lemma lorentz_preserves_spacelike_path
  {n : ℕ}
  {Λ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {X : Fin (n + 1) → ℝ}
-- given
  (hΛ : IsLorentzTransformation n Λ)
  (hX : IsSpacelike n X) :
-- imply
  IsSpacelike n (Λ *ᵥ X) := by
-- proof
  unfold IsSpacelike at *
  rwa [main hΛ]


/--
[lorentz_preserves_spacelike](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/IntroductionToPartialDifferentialEquations/code/CM12/MinkowskiVectors.lean)
-/
public abbrev MinkowskiVectors.lorentz_preserves_spacelike := @_root_.lorentz_preserves_spacelike_path



/--
[lorentz_preserves_null](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/IntroductionToPartialDifferentialEquations/code/CM12/MinkowskiVectors.lean)
-/
@[path]
private lemma lorentz_preserves_null_path
  {n : ℕ}
  {Λ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {X : Fin (n + 1) → ℝ}
-- given
  (hΛ : IsLorentzTransformation n Λ)
  (hX : IsNull n X) :
-- imply
  IsNull n (Λ *ᵥ X) := by
-- proof
  unfold IsNull at *
  rwa [main hΛ]


/--
[lorentz_preserves_null](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/IntroductionToPartialDifferentialEquations/code/CM12/MinkowskiVectors.lean)
-/
public abbrev MinkowskiVectors.lorentz_preserves_null := @_root_.lorentz_preserves_null_path



/--
[lorentz_preserves_causal](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/IntroductionToPartialDifferentialEquations/code/CM12/MinkowskiVectors.lean)
-/
@[path]
private lemma lorentz_preserves_causal_path
  {n : ℕ}
  {Λ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {X : Fin (n + 1) → ℝ}
-- given
  (hΛ : IsLorentzTransformation n Λ)
  (hX : IsCausal n X) :
-- imply
  IsCausal n (Λ *ᵥ X) := by
-- proof
  cases hX with
  | inl h => exact Or.inl (lorentz_preserves_timelike_path hΛ h)
  | inr h => exact Or.inr (lorentz_preserves_null_path hΛ h)


/--
[lorentz_preserves_causal](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/IntroductionToPartialDifferentialEquations/code/CM12/MinkowskiVectors.lean)
-/
public abbrev MinkowskiVectors.lorentz_preserves_causal := @_root_.lorentz_preserves_causal_path



/--
[lorentz_preserves_causal_character](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/IntroductionToPartialDifferentialEquations/code/CM12/MinkowskiVectors.lean)
-/
@[path]
private lemma lorentz_preserves_causal_character_path
  {n : ℕ}
  {Λ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {X : Fin (n + 1) → ℝ}
-- given
  (hΛ : IsLorentzTransformation n Λ) :
-- imply
  (IsTimelike n X → IsTimelike n (Λ *ᵥ X)) ∧ (IsSpacelike n X → IsSpacelike n (Λ *ᵥ X)) ∧ (IsNull n X → IsNull n (Λ *ᵥ X)) :=
-- proof
  ⟨fun h => lorentz_preserves_timelike_path hΛ h,
    fun h => lorentz_preserves_spacelike_path hΛ h,
    fun h => lorentz_preserves_null_path hΛ h⟩


-- created on 2026-10-23
-- updated on 2026-12-30