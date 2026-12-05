module
public import Theorem.NumberTheory.NumberField.RayClass.RayGroup.Part3
public import Lemma.Nat.NumberField.RayClass.RayGroup


/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExtTest/NumberTheory/NumberField/RayClass/RayGroup.lean -/

@[expose] public noncomputable section

open scoped Classical nonZeroDivisors
open NumberField


namespace N403RayGroupTest

variable {K : Type*} [Field K] [NumberField K]

example (m : Modulus K) :
    (1 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) ∈ Modulus.coprimeFractionalIdeals m :=
  one_mem _

example (m : Modulus K) : Modulus.CongruentOneAtFinitePart m 1 :=
  fun _ _ => Or.inl rfl

example (m : Modulus K) : Modulus.PositiveAtInfinitePart m 1 :=
  Nat.NumberField.RayClass.RayGroup.positiveAtInfinitePart_one_aux m

example (m : Modulus K) : Modulus.IsRayElementOne m 1 :=
  Modulus.isRayElementOne_one m

example (m : Modulus K) :
    (⟨toPrincipalIdeal (𝓞 K) K 1,
      Subgroup.mem_comap.mp (Modulus.isRayElementOne_one m).1⟩ :
      Modulus.coprimeFractionalIdeals m) ∈ Modulus.rayGroup m :=
  Modulus.mem_rayGroup_of_isRayElementOne m 1 (Modulus.isRayElementOne_one m)

example (m : Modulus K) : CommGroup (Modulus.coprimeFractionalIdeals m) :=
  inferInstance

example (m : Modulus K) :
    Group (Modulus.coprimeFractionalIdeals m ⧸ Modulus.rayGroup m) :=
  inferInstance

end N403RayGroupTest
