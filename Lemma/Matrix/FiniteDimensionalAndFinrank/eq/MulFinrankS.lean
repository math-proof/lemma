module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Theorem.v1.Atlas.AlgebraNotes.code.FieldExtensions
open FieldExtensions
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[tower_law](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/FieldExtensions.lean)
-/
@[path]
private lemma main
  {F E K : Type*}
  [Field F]
  [Field E]
  [Field K]
  [Algebra F E]
  [Algebra E K]
  [Algebra F K]
  [IsScalarTower F E K]
  [FiniteDimensional F E]
  [FiniteDimensional E K] :
-- imply
  FiniteDimensional F K ∧ Module.finrank F K = Module.finrank F E * Module.finrank E K :=
-- proof
  ⟨FiniteDimensional.trans F E K, (Module.finrank_mul_finrank F E K).symm⟩


/--
[tower_law](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/FieldExtensions.lean)
-/
public abbrev FieldExtensions.tower_law := @_root_.main



/--
[finiteDimensional_tower_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/FieldExtensions.lean)
-/
@[path]
private lemma finiteDimensional_tower_iff_path
  {K F E : Type*}
  [Field K]
  [Field F]
  [Field E]
  [Algebra K F]
  [Algebra F E]
  [Algebra K E]
  [IsScalarTower K F E] :
-- imply
  (Module.finrank K F * Module.finrank F E = Module.finrank K E) ∧ (FiniteDimensional K E ↔ FiniteDimensional K F ∧ FiniteDimensional F E) := by
-- proof
  refine ⟨Module.finrank_mul_finrank K F E, ?_⟩
  constructor
  · intro h
    exact ⟨FiniteDimensional.left K F E, FiniteDimensional.right K F E⟩
  · intro ⟨h1, h2⟩
    exact FiniteDimensional.trans K F E


/--
[finiteDimensional_tower_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/FieldExtensions.lean)
-/
public abbrev FieldExtensions.finiteDimensional_tower_iff := @_root_.finiteDimensional_tower_iff_path



/--
[algebraic_operations](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/FieldExtensions.lean)
-/
@[path]
private lemma algebraic_operations_path
  [Field K]
  [Field L]
  [Algebra K L]
  {α β : L}
-- given
  (hα : IsAlgebraic K α)
  (hβ : IsAlgebraic K β) :
-- imply
  IsAlgebraic K (α + β) ∧ IsAlgebraic K (α * β) ∧ IsAlgebraic K (α / β) :=
-- proof
  ⟨hα.add hβ, hα.mul hβ, div_eq_mul_inv α β ▸ hα.mul (IsAlgebraic.inv_iff.mpr hβ)⟩


/--
[algebraic_operations](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/FieldExtensions.lean)
-/
public abbrev FieldExtensions.algebraic_operations := @_root_.algebraic_operations_path



/--
[isAlgebraic_def](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/FieldExtensions.lean)
-/
@[path]
private lemma isAlgebraic_def_path
  [Field K]
  [Field L]
  [Algebra K L]
  {α : L} :
-- imply
  IsAlgebraic K α ↔ ∃ p : Polynomial K, p ≠ 0 ∧ Polynomial.aeval α p = 0 :=
-- proof
  Iff.rfl


/--
[isAlgebraic_def](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/FieldExtensions.lean)
-/
public abbrev FieldExtensions.isAlgebraic_def := @_root_.isAlgebraic_def_path



/--
[isAlgebraic_iff_adjoin_finiteDimensional](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/FieldExtensions.lean)
-/
@[path]
private lemma isAlgebraic_iff_adjoin_finiteDimensional_path
  [Field K]
  [Field L]
  [Algebra K L]
  {α : L} :
-- imply
  IsAlgebraic K α ↔ FiniteDimensional K ↥(IntermediateField.adjoin K {α}) := by
-- proof
  rw [isAlgebraic_iff_isIntegral]
  constructor
  · exact IntermediateField.adjoin.finiteDimensional
  · intro h
    have hgen := IsIntegral.of_finite K (IntermediateField.AdjoinSimple.gen K α)
    have hcast := IntermediateField.AdjoinSimple.algebraMap_gen K α
    exact hcast ▸ (IsIntegral.map
      (IsScalarTower.toAlgHom K (IntermediateField.adjoin K {α}) L) hgen)


-- created on 2026-10-23
-- updated on 2026-12-30