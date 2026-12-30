module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.Height.Absolute
open IntermediateField Polynomial
open NumberField
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[primitiveIntMinpoly_ne_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Height/Absolute.lean)
-/
@[path]
private lemma main
  [Field K] [Algebra ℚ K]
  {x : K} :
-- imply
  primitiveIntMinpoly x ≠ 0 :=
-- proof
  Polynomial.primPart_ne_zero _


/--
[primitiveIntMinpoly_ne_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Height/Absolute.lean)
-/
public abbrev NumberField.primitiveIntMinpoly_ne_zero := @_root_.main


/--
[primitiveIntMinpoly_isPrimitive](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Height/Absolute.lean)
-/
@[path]
private lemma primitiveIntMinpoly_isPrimitive_path
  [Field K] [Algebra ℚ K]
  {x : K} :
-- imply
  (primitiveIntMinpoly x).IsPrimitive :=
-- proof
  Polynomial.isPrimitive_primPart _


/--
[primitiveIntMinpoly_isPrimitive](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Height/Absolute.lean)
-/
public abbrev NumberField.primitiveIntMinpoly_isPrimitive := @_root_.primitiveIntMinpoly_isPrimitive_path


/--
[primitiveIntMinpoly_natDegree](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Height/Absolute.lean)
-/
@[path]
private lemma primitiveIntMinpoly_natDegree_path
  [Field K] [Algebra ℚ K]
  (x : K) :
-- imply
  (primitiveIntMinpoly x).natDegree = (minpoly ℚ x).natDegree := by
-- proof
  rw [primitiveIntMinpoly, Polynomial.natDegree_primPart]
  let q := IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ x)
  have hmap : (q.map (algebraMap ℤ ℚ)).natDegree = q.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective q
  obtain ⟨b, hb, hspec⟩ :=
    IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) (minpoly ℚ x)
  have hsmul : (b • minpoly ℚ x).natDegree = (minpoly ℚ x).natDegree :=
    Polynomial.natDegree_smul (minpoly ℚ x) (nonZeroDivisors.ne_zero hb)
  rwa [← hmap, hspec]


/--
[primitiveIntMinpoly_natDegree](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Height/Absolute.lean)
-/
public abbrev NumberField.primitiveIntMinpoly_natDegree := @_root_.primitiveIntMinpoly_natDegree_path


/--
[primitiveIntMinpoly_algHom_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Height/Absolute.lean)
-/
@[path]
private lemma primitiveIntMinpoly_algHom_eq_path
  [Field K] [Algebra ℚ K] [Field L] [Algebra ℚ L]
  {f : K →ₐ[ℚ] L}
  {x : K}
-- given
  (hf : Function.Injective f) :
-- imply
  primitiveIntMinpoly (f x) = primitiveIntMinpoly x := by
-- proof
  simp only [primitiveIntMinpoly, minpoly.algHom_eq f hf x]


/--
[primitiveIntMinpoly_algHom_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Height/Absolute.lean)
-/
public abbrev NumberField.primitiveIntMinpoly_algHom_eq := @_root_.primitiveIntMinpoly_algHom_eq_path


/--
[absMulHeight₁_pos](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Height/Absolute.lean)
-/
@[path]
private lemma absMulHeight₁_pos_path
  [Field L] [CharZero L]
  {x : L} :
-- imply
  0 < absMulHeight₁ x := by
-- proof
  rw [absMulHeight₁]
  split_ifs with hx
  · let _ : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {x}) :=
    IntermediateField.adjoin.finiteDimensional hx
    let _ : NumberField (IntermediateField.adjoin ℚ {x}) := {}
    exact Real.rpow_pos_of_pos (Height.mulHeight₁_pos _) _
  · exact zero_lt_one


/--
[absMulHeight₁_pos](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Height/Absolute.lean)
-/
public abbrev NumberField.absMulHeight₁_pos := @_root_.absMulHeight₁_pos_path


/--
[one_le_absMulHeight₁](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Height/Absolute.lean)
-/
@[path]
private lemma one_le_absMulHeight₁_path
  [Field L] [CharZero L]
  (x : L) :
-- imply
  1 ≤ absMulHeight₁ x := by
-- proof
  rw [absMulHeight₁]
  split_ifs with hx
  · let _ : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {x}) :=
    IntermediateField.adjoin.finiteDimensional hx
    let _ : NumberField (IntermediateField.adjoin ℚ {x}) := {}
    exact Real.one_le_rpow (Height.one_le_mulHeight₁ _) (by positivity)
  · rfl


/--
[one_le_absMulHeight₁](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Height/Absolute.lean)
-/
public abbrev NumberField.one_le_absMulHeight₁ := @_root_.one_le_absMulHeight₁_path


/--
[absLogHeight₁_nonneg](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/Height/Absolute.lean)
-/
@[path]
private lemma absLogHeight₁_nonneg_path
  [Field L] [CharZero L]
  {x : L} :
-- imply
  0 ≤ absLogHeight₁ x := by
-- proof
  rw [absLogHeight₁]
  exact Real.log_nonneg (one_le_absMulHeight₁_path x)


-- created on 2026-10-20
-- updated on 2026-12-30