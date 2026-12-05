module
public import Theorem.NumberTheory.NumberField.RayClass.RayGroup.Part3
open scoped nonZeroDivisors
open NumberField Modulus


/--
[IsRayElementOne.mem_rayElements](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/RayClass/RayGroup.lean)
-/
@[path]
private lemma main
  [Field K] [NumberField K]
  {m : Modulus K}
  {x : Kˣ}
-- given
  (h : IsRayElementOne m x) :
-- imply
  x ∈ rayElements m :=
-- proof
  h.1

/--
[IsRayElementOne.congruent](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/RayClass/RayGroup.lean)
-/
@[path]
private lemma IsRayElementOne_congruent_aux
  [Field K] [NumberField K]
  {m : Modulus K}
  {x : Kˣ}
-- given
  (h : IsRayElementOne m x) :
-- imply
  CongruentOneAtFinitePart m x :=
-- proof
  h.2.1

/--
[IsRayElementOne.positive](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/RayClass/RayGroup.lean)
-/
@[path]
private lemma IsRayElementOne_positive_aux
  [Field K] [NumberField K]
  {m : Modulus K}
  {x : Kˣ}
-- given
  (h : IsRayElementOne m x) :
-- imply
  PositiveAtInfinitePart m x :=
-- proof
  h.2.2

/--
[positiveAtInfinitePart_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/RayClass/RayGroup.lean)
-/
@[path]
private lemma positiveAtInfinitePart_one_aux
  [Field K] [NumberField K]
  {m : Modulus K} :
-- imply
  PositiveAtInfinitePart m 1 := by
-- proof
  intro w _
  simp [Units.val_one, map_one]

/--
[isRayElementOne_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/RayClass/RayGroup.lean)
-/
@[path]
private lemma isRayElementOne_one_aux
  [Field K] [NumberField K]
  {m : Modulus K} :
-- imply
  IsRayElementOne m 1 :=
-- proof
  ⟨one_mem _, congruentOneAtFinitePart_one m, positiveAtInfinitePart_one_aux⟩

/--
[mem_coprimeFractionalIdeals_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/RayClass/RayGroup.lean)
-/
@[path]
private lemma mem_coprimeFractionalIdeals_iff_eq
  [Field K] [NumberField K]
  {m : Modulus K}
  {u : (FractionalIdeal (𝓞 K)⁰ K)ˣ} :
-- imply
  u ∈ coprimeFractionalIdeals m ↔
    ∀ v, finiteSupported m v →
    FractionalIdeal.count K v (u : FractionalIdeal (𝓞 K)⁰ K) = 0 := by
-- proof
  apply NumberField.Modulus.mem_coprimeFractionalIdeals_iff m u

/--
[mem_rayElements_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/RayClass/RayGroup.lean)
-/
@[path]
private lemma mem_rayElements_iff_eq
  [Field K] [NumberField K]
  {m : Modulus K}
  {x : Kˣ} :
-- imply
  x ∈ rayElements m ↔
    toPrincipalIdeal (𝓞 K) K x ∈
    coprimeFractionalIdeals m := by
-- proof
  apply NumberField.Modulus.mem_rayElements_iff m x

/--
[rayGenerators_mem_of_isRayElementOne](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/RayClass/RayGroup.lean)
-/
@[path]
private lemma rayGenerators_mem_of_isRayElementOne_eq
  [Field K] [NumberField K]
  {m : Modulus K}
  {x : Kˣ}
-- given
  (hx : IsRayElementOne m x) :
-- imply
  (⟨toPrincipalIdeal (𝓞 K) K x,
    Subgroup.mem_comap.mp hx.1⟩ :
    coprimeFractionalIdeals m) ∈ rayGenerators m := by
-- proof
  apply NumberField.Modulus.rayGenerators_mem_of_isRayElementOne m x hx

/--
[mem_rayGroup_of_isRayElementOne](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/RayClass/RayGroup.lean)
-/
@[path]
private lemma mem_rayGroup_of_isRayElementOne_eq
  [Field K] [NumberField K]
  {m : Modulus K}
  {x : Kˣ}
-- given
  (hx : IsRayElementOne m x) :
-- imply
  (⟨toPrincipalIdeal (𝓞 K) K x,
    Subgroup.mem_comap.mp hx.1⟩ :
    coprimeFractionalIdeals m) ∈ rayGroup m := by
-- proof
  apply NumberField.Modulus.mem_rayGroup_of_isRayElementOne m x hx

/--
[rayGroup_closure_le](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/RayClass/RayGroup.lean)
-/
@[path]
private lemma rayGroup_closure_le_eq
  [Field K] [NumberField K]
  {m : Modulus K}
  {H : Subgroup (coprimeFractionalIdeals m)}
-- given
  (h : rayGenerators m ⊆ (↑H : Set _)) :
-- imply
  rayGroup m ≤ H := by
-- proof
  apply NumberField.Modulus.rayGroup_closure_le h

/--
[congruentOneAtFinitePart_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/RayClass/RayGroup.lean)
-/
@[path]
private lemma congruentOneAtFinitePart_one_eq
  [Field K] [NumberField K]
  {m : Modulus K} :
-- imply
  CongruentOneAtFinitePart m 1 := by
-- proof
  apply NumberField.Modulus.congruentOneAtFinitePart_one m


-- created on 2026-10-20
-- updated on 2026-11-13
