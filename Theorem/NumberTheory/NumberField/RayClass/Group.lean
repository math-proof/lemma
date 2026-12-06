module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.NumberField.RayClass.Group


public section

open scoped nonZeroDivisors
open NumberField Modulus


namespace NumberField.Modulus

/-- Surjectivity of the ray class map onto the ray class group. -/
lemma rayClassMap_surjective
  [Field K] [NumberField K]
  {m : Modulus K} :
-- imply
  Function.Surjective (rayClassMap (K := K) m) :=
-- proof
  QuotientGroup.mk'_surjective _

/-- The kernel of the ray class map is the ray group. -/
lemma rayClassMap_ker
  [Field K] [NumberField K]
  {m : Modulus K} :
-- imply
  MonoidHom.ker (rayClassMap (K := K) m) = rayGroup m :=
-- proof
  QuotientGroup.ker_mk' _

/-- The ray class map sends exactly the ray group to one. -/
lemma rayClassMap_eq_one_iff
  [Field K] [NumberField K]
  {m : Modulus K}
  {x : coprimeFractionalIdeals m} :
-- imply
  rayClassMap m x = 1 ↔ x ∈ rayGroup m :=
-- proof
  QuotientGroup.eq_one_iff x

/-- Equality of ray classes is divisibility by an element of the ray group. -/
lemma rayClassMap_eq_rayClassMap_iff
  [Field K] [NumberField K]
  {m : Modulus K}
  {a b : coprimeFractionalIdeals m} :
-- imply
  rayClassMap m a = rayClassMap m b ↔ a / b ∈ rayGroup m := by
-- proof
  simpa [rayClassMap, RayClassGroup] using
    (QuotientGroup.eq_iff_div_mem (N := rayGroup m) (x := a) (y := b))

end NumberField.Modulus


-- created on 2026-12-06
