module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.EllipticCurves.code.AlgebraicNumbers
open AlgebraicNumber
open NumberField
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[isAlgebraicNumber_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/AlgebraicNumbers.lean)
-/
@[path]
private lemma main
  {α : ℂ} :
-- imply
  IsAlgebraicNumber α ↔ IsAlgebraic ℚ α :=
-- proof
  Iff.rfl


/--
[isAlgebraicNumber_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/AlgebraicNumbers.lean)
-/
public abbrev AlgebraicNumber.isAlgebraicNumber_iff := @_root_.main


/--
[isAlgebraicInteger_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/AlgebraicNumbers.lean)
-/
@[path]
private lemma isAlgebraicInteger_iff_path
  {α : ℂ} :
-- imply
  IsAlgebraicInteger α ↔ IsIntegral ℤ α :=
-- proof
  Iff.rfl
open NumberField


/--
[isAlgebraicInteger_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/AlgebraicNumbers.lean)
-/
public abbrev AlgebraicNumber.isAlgebraicInteger_iff := @_root_.isAlgebraicInteger_iff_path


/--
[ringOfIntegers_isMaximalOrder](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/AlgebraicNumbers.lean)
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


-- created on 2026-10-23
-- updated on 2026-12-30