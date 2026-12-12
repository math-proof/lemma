module
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.NumberField.Order


/--
[le_integralClosure](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/Order.lean)
-/
@[path]
private lemma main
  [Field K] [NumberField K]
  {O : Subalgebra ℤ K}
-- given
  (h : NumberField.IsOrder K O) :
-- imply
  O ≤ integralClosure ℤ K :=
-- proof
  h.1

/--
[isFractionRing](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/Order.lean)
-/
@[path]
private lemma isFractionRing
  [Field K] [NumberField K]
  {O : Subalgebra ℤ K}
-- given
  (h : NumberField.IsOrder K O) :
-- imply
  IsFractionRing O K :=
-- proof
  h.2

/--
[exists_div_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/Order.lean)
-/
@[path]
private lemma exists_div_eq
  [Field K] [NumberField K]
  {O : Subalgebra ℤ K}
  {x : K}
-- given
  (h : NumberField.IsOrder K O) :
-- imply
  ∃ (a b : O), b ≠ 0 ∧ (a : K) / (b : K) = x := by
-- proof
  let _ : IsFractionRing O K := isFractionRing h
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := O) x
  exact ⟨a, b, mem_nonZeroDivisors_iff_ne_zero.mp hb, by simpa using hab⟩

/--
[NumberField.isOrder_integralClosure](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/Order.lean)
-/
@[path]
private lemma isOrder_integralClosure
  [Field K] [NumberField K] :
-- imply
  NumberField.IsOrder K (integralClosure ℤ K) := by
-- proof
  constructor
  · exact le_rfl
  · exact integralClosure.isFractionRing_of_finite_extension ℚ _


-- created on 2026-10-20
-- updated on 2026-12-12
