module
public import Instance.v1.Atlas.LieGroups.code.MaximalQuotients
public import Theorem.Int.Any_EqUeaAction
public import Lemma.Fin.Any_Eq.Ne_0
public import Lemma.Complex.Any_AndSurjective_All_EqSurjAdjointActionTensorBimoduleTrivial.et.All_FiniteComplexHomAdEquivariant.IsHarishChandraBimodule.IsIrreducible
public import Def.v1.Atlas.LieGroups.code.HighestWeightModules.Part2
public import Theorem.v1.Atlas.LieGroups.code.HarishChandraCorollaries
public import Def.v1.Atlas.LieGroups.code.DufloJoseph


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/DufloJoseph.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing
variable {R : Type*} [CommRing R]

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra R 𝔤]

@[elab_as_elim]
theorem UniversalEnvelopingAlgebra.induction
    {motive : UniversalEnvelopingAlgebra R 𝔤 → Prop}
    (halg : ∀ r, motive (algebraMap R (UniversalEnvelopingAlgebra R 𝔤) r))
    (hι : ∀ x, motive (UniversalEnvelopingAlgebra.ι R x))
    (hmul : ∀ a b, motive a → motive b → motive (a * b))
    (hadd : ∀ a b, motive a → motive b → motive (a + b))
    (u : UniversalEnvelopingAlgebra R 𝔤) : motive u := by
  obtain ⟨t, ht⟩ := Quotient.exists_rep u
  change UniversalEnvelopingAlgebra.mkAlgHom R 𝔤 t = u at ht
  subst u
  induction t using TensorAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes]; exact halg r
  | ι x => exact hι x
  | mul a b ha hb => rw [map_mul]; exact hmul _ _ ha hb
  | add a b ha hb => rw [map_add]; exact hadd _ _ ha hb

theorem uea_ad_leibniz (x : 𝔤) (a b : UniversalEnvelopingAlgebra R 𝔤) :
    UniversalEnvelopingAlgebra.ι R x * (a * b) - (a * b) * UniversalEnvelopingAlgebra.ι R x =
    (UniversalEnvelopingAlgebra.ι R x * a - a * UniversalEnvelopingAlgebra.ι R x) * b +
    a * (UniversalEnvelopingAlgebra.ι R x * b - b * UniversalEnvelopingAlgebra.ι R x) := by
  simp only [mul_sub, sub_mul, mul_assoc]; abel

theorem uea_ad_add (x : 𝔤) (v₁ v₂ : UniversalEnvelopingAlgebra R 𝔤) :
    UniversalEnvelopingAlgebra.ι R x * (v₁ + v₂) - (v₁ + v₂) * UniversalEnvelopingAlgebra.ι R x =
    (UniversalEnvelopingAlgebra.ι R x * v₁ - v₁ * UniversalEnvelopingAlgebra.ι R x) +
    (UniversalEnvelopingAlgebra.ι R x * v₂ - v₂ * UniversalEnvelopingAlgebra.ι R x) := by
  simp only [mul_add, add_mul]; abel

theorem uea_comm_rel (x y : 𝔤) :
    UniversalEnvelopingAlgebra.ι R x * UniversalEnvelopingAlgebra.ι R y -
    UniversalEnvelopingAlgebra.ι R y * UniversalEnvelopingAlgebra.ι R x =
    (UniversalEnvelopingAlgebra.ι R) ⁅x, y⁆ := by
  have h := (UniversalEnvelopingAlgebra.ι R (L := 𝔤)).map_lie (x := x) (y := y)
  simp only [LieRing.of_associative_ring_bracket] at h
  exact h.symm

end
