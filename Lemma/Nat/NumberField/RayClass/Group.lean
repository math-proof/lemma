module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.NumberField.RayClass.Group
open scoped nonZeroDivisors
open NumberField Modulus


/--
[rayClassMap_ker](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/RayClass/Group.lean)
-/
@[path]
private lemma main
  [Field K] [NumberField K]
  {m : Modulus K} :
-- imply
  MonoidHom.ker (rayClassMap (K := K) m) = rayGroup m :=
-- proof
  QuotientGroup.ker_mk' _

/--
[rayClassMap_surjective](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/RayClass/Group.lean)
-/
private lemma rayClassMap_surjective_aux
  [Field K] [NumberField K]
  {m : Modulus K} :
-- imply
  Function.Surjective (rayClassMap (K := K) m) :=
-- proof
  QuotientGroup.mk'_surjective _

/--
[rayClassMap_eq_one_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/RayClass/Group.lean)
-/
@[path]
private lemma rayClassMap_eq_one_iff_eq
  [Field K] [NumberField K]
  {m : Modulus K}
  {x : coprimeFractionalIdeals m} :
-- imply
  rayClassMap m x = 1 ↔ x ∈ rayGroup m :=
-- proof
  QuotientGroup.eq_one_iff x

/--
[rayClassMap_eq_rayClassMap_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/RayClass/Group.lean)
-/
private lemma rayClassMap_eq_rayClassMap_iff_aux
  [Field K] [NumberField K]
  {m : Modulus K}
  {a b : coprimeFractionalIdeals m} :
-- imply
  rayClassMap m a = rayClassMap m b ↔ a / b ∈ rayGroup m := by
-- proof
  simpa [rayClassMap, RayClassGroup] using
    (QuotientGroup.eq_iff_div_mem (N := rayGroup m) (x := a) (y := b))


-- created on 2026-10-20
-- updated on 2026-12-06
