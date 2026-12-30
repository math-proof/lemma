module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
open NumberField
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[ringOfIntegers_isOrder](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/MaximalOrder.lean)
-/
@[path]
private lemma main
  {K : Type*}
  [Field K]
  [NumberField K] :
-- imply
  Module.Free ℤ (𝓞 K) ∧ Module.finrank ℤ (𝓞 K) = Module.finrank ℚ K :=
-- proof
  ⟨inferInstance, RingOfIntegers.rank K⟩


/--
[ringOfIntegers_isOrder](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/MaximalOrder.lean)
-/
public abbrev ringOfIntegers_isOrder := @_root_.main


/--
[ringOfIntegers_isMaximalOrder](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/MaximalOrder.lean)
-/
@[path]
private lemma ringOfIntegers_isMaximalOrder_path
  {K : Type*}
  [Field K]
  [NumberField K]
  {O : Subalgebra ℤ K}
  [Module.Finite ℤ O] :
-- imply
  O ≤ integralClosure ℤ K := by
-- proof
  intro x hx
  exact (IsIntegral.of_finite ℤ (⟨x, hx⟩ : O)).algebraMap


/--
[ringOfIntegers_isMaximalOrder](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/MaximalOrder.lean)
-/
public abbrev ringOfIntegers_isMaximalOrder := @_root_.ringOfIntegers_isMaximalOrder_path


/--
[ringOfIntegers_unique_maximalOrder](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/MaximalOrder.lean)
-/
@[path]
private lemma ringOfIntegers_unique_maximalOrder_path
  {K : Type*}
  [Field K]
  [NumberField K]
  {O : Subalgebra ℤ K}
  [Module.Finite ℤ O]
-- given
  (hmax : ∀ (O' : Subalgebra ℤ K), [Module.Finite ℤ O'] → O ≤ O' → O' ≤ O) :
-- imply
  O = integralClosure ℤ K := by
-- proof
  apply le_antisymm
  · exact ringOfIntegers_isMaximalOrder_path
  · have : Module.Finite ℤ ↥(integralClosure ℤ K) := inferInstanceAs (Module.Finite ℤ (𝓞 K))
    exact hmax (integralClosure ℤ K) ringOfIntegers_isMaximalOrder_path


-- created on 2026-10-23
-- updated on 2026-12-30