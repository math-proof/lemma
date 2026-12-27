module
public import Initialize.Tactic.Attr.Basic
public import Mathlib.GroupTheory.Coxeter.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Def.v1.Atlas.Buildings.code.HeckeAlgebra.Generalized.Part2
public import Structure.GeneralizedHecke.HeckeConvolutionIdentities.Type_RingHAlgH.Function.Function.Function_Function.Function_Function.All_EqMulCh_omega_Ch_weyl_Ch_full.All_EqMulCh_weyl_Ch_omega_Ch_full_OmegaConj
open GeneralizedHecke GeneralizedHecke.OmegaConvolutionData GeneralizedHecke.HeckeConvolutionIdentities


public abbrev GeneralizedHecke.GeneralizedBNPairData.borelInLabelPreserving_holds
  [Group G]
  {d : GeneralizedBNPairData G} :
-- imply
  d.BorelInLabelPreserving :=
-- proof
  d.borel_in_labelPreserving

/--
[GeneralizedBNPairData.borelInLabelPreserving_holds](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/HeckeAlgebra/Generalized.lean)
-/
@[path]
private lemma main
  [Group G]
  {d : GeneralizedBNPairData G} :
-- imply
  d.BorelInLabelPreserving :=
-- proof
  GeneralizedBNPairData.borelInLabelPreserving_holds (d := d)


public abbrev GeneralizedHecke.GeneralizedBNPairData.normalizerRestrictedIsIntersection_holds
  [Group G]
  {d : GeneralizedBNPairData G} :
-- imply
  d.NormalizerRestrictedIsIntersection := by
-- proof
  intro g
  rw [d.normalizerRestricted_eq, Subgroup.mem_inf]

/--
[GeneralizedBNPairData.normalizerRestrictedIsIntersection_holds](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/HeckeAlgebra/Generalized.lean)
-/
@[path]
private lemma normalizerRestrictedIsIntersection_holds_path
  [Group G]
  {d : GeneralizedBNPairData G} :
-- imply
  d.NormalizerRestrictedIsIntersection :=
-- proof
  GeneralizedBNPairData.normalizerRestrictedIsIntersection_holds (d := d)


public abbrev GeneralizedHecke.GeneralizedBNPairData.torusIsIntersection_holds
  [Group G]
  {d : GeneralizedBNPairData G} :
-- imply
  d.TorusIsIntersection := by
-- proof
  intro g
  rw [d.torus_eq, Subgroup.mem_inf]

/--
[GeneralizedBNPairData.torusIsIntersection_holds](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/HeckeAlgebra/Generalized.lean)
-/
@[path]
private lemma torusIsIntersection_holds_path
  [Group G]
  {d : GeneralizedBNPairData G} :
-- imply
  d.TorusIsIntersection :=
-- proof
  GeneralizedBNPairData.torusIsIntersection_holds (d := d)


public abbrev GeneralizedHecke.GeneralizedBNPairData.torusRestrictedIsIntersection_holds
  [Group G]
  {d : GeneralizedBNPairData G} :
-- imply
  d.TorusRestrictedIsIntersection := by
-- proof
  intro g
  rw [d.torusRestricted_eq, Subgroup.mem_inf]

/--
[GeneralizedBNPairData.torusRestrictedIsIntersection_holds](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/HeckeAlgebra/Generalized.lean)
-/
@[path]
private lemma torusRestrictedIsIntersection_holds_path
  [Group G]
  {d : GeneralizedBNPairData G} :
-- imply
  d.TorusRestrictedIsIntersection :=
-- proof
  GeneralizedBNPairData.torusRestrictedIsIntersection_holds (d := d)


public abbrev GeneralizedHecke.biInvariant_const
  [Group G]
  {B : Subgroup G}
  {c : R} :
-- imply
  BiInvariantFunction B (fun _ : G => c) :=
-- proof
  fun _ _ _ _ _ => rfl

/--
[biInvariant_const](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/HeckeAlgebra/Generalized.lean)
-/
@[path]
private lemma biInvariant_const_path
  [Group G]
  {B : Subgroup G}
  {c : R} :
-- imply
  BiInvariantFunction B (fun _ : G => c) :=
-- proof
  biInvariant_const (B := B) (c := c)


public abbrev GeneralizedHecke.OmegaConvolutionData.algHomToH_injective
  [CommRing k] [Group Ω]
  {d : OmegaConvolutionData k Ω} :
-- imply
  Function.Injective d.algHomToH := by
-- proof
  intro x y hxy
  suffices h : ∀ a : MonoidAlgebra k Ω, d.algHomToH a = 0 → a = 0 by
    have := h (x - y) (by rw [map_sub]; exact sub_eq_zero.mpr hxy)
    exact sub_eq_zero.mp this
  intro a ha
  have hli := d.ch_linearIndependent
  rw [linearIndependent_iff] at hli
  apply MonoidAlgebra.coeff_injective
  apply hli a.coeff
  rw [Finsupp.linearCombination_apply]
  simp only [algHomToH, MonoidAlgebra.lift_apply, chMonoidHom] at ha
  exact ha

/--
[algHomToH_injective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/HeckeAlgebra/Generalized.lean)
-/
@[path]
private lemma algHomToH_injective_path
  [CommRing k] [Group Ω]
  {d : OmegaConvolutionData k Ω} :
-- imply
  Function.Injective d.algHomToH :=
-- proof
  OmegaConvolutionData.algHomToH_injective (d := d)


public abbrev GeneralizedHecke.HeckeConvolutionIdentities.commutation_relation
  [CommRing k] [Group Ω] [Group W]
  {d : HeckeConvolutionIdentities k Ω W}
  {σ : Ω}
  {w : W} :
-- imply
  d.ch_weyl w * d.ch_omega σ = d.ch_omega σ * d.ch_weyl (d.omegaConj σ w) := by
-- proof
  rw [d.conv_right w σ, ← d.conv_left σ (d.omegaConj σ w)]

/--
[commutation_relation](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/HeckeAlgebra/Generalized.lean)
-/
@[path]
private lemma commutation_relation_path
  [CommRing k] [Group Ω] [Group W]
  {d : HeckeConvolutionIdentities k Ω W}
  {σ : Ω}
  {w : W} :
-- imply
  d.ch_weyl w * d.ch_omega σ = d.ch_omega σ * d.ch_weyl (d.omegaConj σ w) :=
-- proof
  HeckeConvolutionIdentities.commutation_relation (d := d) (σ := σ) (w := w)


public abbrev GeneralizedHecke.HeckeConvolutionIdentities.ch_full_factorization
  [CommRing k] [Group Ω] [Group W]
  {d : HeckeConvolutionIdentities k Ω W}
  {σ : Ω}
  {w : W} :
-- imply
  d.ch_full σ w = d.ch_omega σ * d.ch_weyl w :=
-- proof
  (d.conv_left σ w).symm

/--
[ch_full_factorization](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/HeckeAlgebra/Generalized.lean)
-/
@[path]
private lemma ch_full_factorization_path
  [CommRing k] [Group Ω] [Group W]
  {d : HeckeConvolutionIdentities k Ω W}
  {σ : Ω}
  {w : W} :
-- imply
  d.ch_full σ w = d.ch_omega σ * d.ch_weyl w :=
-- proof
  HeckeConvolutionIdentities.ch_full_factorization (d := d) (σ := σ) (w := w)


-- created on 2026-10-24
-- updated on 2026-12-14
