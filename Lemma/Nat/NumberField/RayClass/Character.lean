module
public import Def.NumberTheory.NumberField.RayClass.Character
open scoped nonZeroDivisors
open NumberField Modulus


/--
[trivialCharacter_apply](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/RayClass/Character.lean)
-/
@[path]
private lemma main
  [Field K] [NumberField K]
  {m : Modulus K}
  {x : RayClassGroup m} :
-- imply
  trivialCharacter m x = 1 :=
-- proof
  rfl

/--
[RayClassCharacter_apply_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/RayClass/Character.lean)
-/
@[path]
private lemma RayClassCharacter_apply_one_aux
  [Field K] [NumberField K]
  {m : Modulus K}
  {chi : RayClassCharacter m} :
-- imply
  chi 1 = 1 :=
-- proof
  map_one chi

/--
[RayClassCharacter_apply_mul](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/RayClass/Character.lean)
-/
@[path]
private lemma RayClassCharacter_apply_mul_aux
  [Field K] [NumberField K]
  {m : Modulus K}
  {chi : RayClassCharacter m}
  {a b : RayClassGroup m} :
-- imply
  chi (a * b) = chi a * chi b :=
-- proof
  map_mul chi a b

/--
[pullback_apply](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/RayClass/Character.lean)
-/
@[path]
private lemma pullback_apply_aux
  [Field K] [NumberField K]
  {m : Modulus K}
  {chi : RayClassCharacter m}
  {x : coprimeFractionalIdeals m} :
-- imply
  pullback chi x = chi (rayClassMap m x) :=
-- proof
  rfl

/--
[pullback_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/RayClass/Character.lean)
-/
@[path]
private lemma pullback_one_aux
  [Field K] [NumberField K]
  {m : Modulus K}
  {chi : RayClassCharacter m} :
-- imply
  pullback chi 1 = 1 :=
-- proof
  map_one _

/--
[pullback_mul](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/RayClass/Character.lean)
-/
@[path]
private lemma pullback_mul_aux
  [Field K] [NumberField K]
  {m : Modulus K}
  {chi : RayClassCharacter m}
  {a b : coprimeFractionalIdeals m} :
-- imply
  pullback chi (a * b) = pullback chi a * pullback chi b :=
-- proof
  map_mul _ _ _

/--
[pullback_eq_one_of_mem_rayGroup](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/RayClass/Character.lean)
-/
@[path]
private lemma pullback_eq_one_of_mem_rayGroup_aux
  [Field K] [NumberField K]
  {m : Modulus K}
  {chi : RayClassCharacter m}
  {x : coprimeFractionalIdeals m}
-- given
  (h : x ∈ rayGroup m) :
-- imply
  pullback chi x = 1 := by
-- proof
  rw [pullback_apply_aux, rayClassMap_eq_one_iff.mpr h, map_one]

/--
[evalComplex_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/RayClass/Character.lean)
-/
@[path]
private lemma evalComplex_one_aux
  [Field K] [NumberField K]
  {m : Modulus K}
  {chi : RayClassCharacter m} :
-- imply
  evalComplex chi 1 = 1 := by
-- proof
  simp only [evalComplex, map_one]

/--
[evalComplex_mul](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/RayClass/Character.lean)
-/
@[path]
private lemma evalComplex_mul_aux
  [Field K] [NumberField K]
  {m : Modulus K}
  {chi : RayClassCharacter m}
  {a b : RayClassGroup m} :
-- imply
  evalComplex chi (a * b) = evalComplex chi a * evalComplex chi b := by
-- proof
  simp only [evalComplex, map_mul]

/--
[evalComplex_rayGroup](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/RayClass/Character.lean)
-/
@[path]
private lemma evalComplex_rayGroup_aux
  [Field K] [NumberField K]
  {m : Modulus K}
  {chi : RayClassCharacter m}
  {x : coprimeFractionalIdeals m}
-- given
  (h : x ∈ rayGroup m) :
-- imply
  evalComplex chi (rayClassMap m x) = 1 := by
-- proof
  rw [rayClassMap_eq_one_iff.mpr h, evalComplex_one_aux]

/--
[extendByZero_of_mem](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/RayClass/Character.lean)
-/
@[path]
private lemma extendByZero_of_mem_aux
  [Field K] [NumberField K]
  {m : Modulus K}
  {chi : RayClassCharacter m}
  {I : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
-- given
  (h : I ∈ coprimeFractionalIdeals m) :
-- imply
  extendByZero chi I =
    Circle.coeHom (chi (rayClassMap m ⟨I, h⟩)) := by
-- proof
  simp [extendByZero, h]

/--
[extendByZero_of_not_mem](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/RayClass/Character.lean)
-/
@[path]
private lemma extendByZero_of_not_mem_aux
  [Field K] [NumberField K]
  {m : Modulus K}
  {chi : RayClassCharacter m}
  {I : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
-- given
  (h : I ∉ coprimeFractionalIdeals m) :
-- imply
  extendByZero chi I = 0 := by
-- proof
  simp [extendByZero, h]


-- created on 2026-10-20
-- updated on 2026-11-13
