module
public import Def.v1.Atlas.AlgebraicTopologyI.code.Section26.Part8
public import Theorem.Set.Atlas.v1.AlgebraicTopologyI.code.Section26
public import Theorem.Set.Atlas.v1.AlgebraicTopologyI.code.Section34
public import Theorem.v1.Atlas.AlgebraicTopologyI.code.Section34.Part3
public import Mathlib.Topology.Separation.Regular
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Category.TopCat.Opens
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Colimit.Module
public import Mathlib.Order.Cofinal
public import Mathlib.Algebra.Exact
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.CategoryTheory.Linear.Yoneda
public import Instance.DirectedSystem.AbsLFamily.Fun_AbsLBond
open Set
open CategoryTheory Limits
open scoped Simplicial

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/Section35.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-- Pointwise rel-to-abs map at a single neighborhood pair `i = (U, V)`:
$H^p(U, V) \to H^p(U)$, from the kernel inclusion. -/
noncomputable def CechCohomology.ptRelToAbs
    (X : Type) [TopologicalSpace X] (K L : Set X) (p : ℕ)
    (i : CechCohomology.lesIndexType X K L) :
    CechCohomology.relFamily X K L p i →+ CechCohomology.absKFamily X K L p i :=
  (HomologicalComplex.homologyMap
    (CategoryTheory.Limits.kernel.ι
      (SingularCohomology.restrictionCochainMap ℤ (ModuleCat.of ℤ ℤ)
        (CechCohomology.relNbhdInclusion i))) p).hom.toAddMonoidHom

/-- Pointwise restriction map at `i = (U, V)`: $H^p(U) \to H^p(V)$, induced by
pullback along the inclusion $V \hookrightarrow U$. -/
noncomputable def CechCohomology.ptRestrict
    (X : Type) [TopologicalSpace X] (K L : Set X) (p : ℕ)
    (i : CechCohomology.lesIndexType X K L) :
    CechCohomology.absKFamily X K L p i →+ CechCohomology.absLFamily X K L p i :=
  (HomologicalComplex.homologyMap
    (SingularCohomology.restrictionCochainMap ℤ (ModuleCat.of ℤ ℤ)
      (CechCohomology.relNbhdInclusion i)) p).hom.toAddMonoidHom


private lemma epi_linearYoneda_map_op_of_splitMono {X Y G : ModuleCat.{0} ℤ}
    (f : X ⟶ Y) [IsSplitMono f] :
    CategoryTheory.Epi (((linearYoneda ℤ (ModuleCat ℤ)).obj G).map f.op) := by
  classical
  let s : SplitMono f := Classical.choice (IsSplitMono.exists_splitMono (f := f))
  rw [ModuleCat.epi_iff_surjective]
  intro ψ
  change X ⟶ G at ψ
  refine ⟨s.retraction ≫ ψ, ?_⟩
  change (Linear.leftComp ℤ G f) (s.retraction ≫ ψ) = ψ
  change (f ≫ (s.retraction ≫ ψ) : X ⟶ G) = ψ
  rw [← Category.assoc, s.id, Category.id_comp]

private lemma sigmaMap'_splitMono {α β : Type} (f : α → β) (hf : Function.Injective f) :
    IsSplitMono (Limits.Sigma.map' (f := fun _ : β => ModuleCat.of ℤ ℤ)
      (g := fun _ : α => ModuleCat.of ℤ ℤ) f (fun _ => 𝟙 _)) := by
  classical
  rcases isEmpty_or_nonempty α with hα | hα
  · refine IsSplitMono.mk' ⟨0, ?_⟩
    apply Limits.Sigma.hom_ext
    intro a
    exact isEmptyElim a
  · let g : β → α := Function.invFun f
    have hg : Function.LeftInverse g f := Function.leftInverse_invFun hf
    refine IsSplitMono.mk' ⟨Limits.Sigma.map' (f := fun _ : α => ModuleCat.of ℤ ℤ)
      (g := fun _ : β => ModuleCat.of ℤ ℤ) g (fun _ => 𝟙 _), ?_⟩
    apply Limits.Sigma.hom_ext
    intro a
    simp [Limits.Sigma.ι_comp_map', hg a]

private lemma relNbhdInclusion_mono {X : Type} [TopologicalSpace X] {K L : Set X}
    (i : CechCohomology.lesIndexType X K L) :
    Mono (CechCohomology.relNbhdInclusion i) := by
  rw [TopCat.mono_iff_injective]
  intro x y h
  exact Subtype.ext (congrArg (fun z : (i.U.1 : Set X) => (z : X)) h)

private lemma restrictionCochainMap_epi {X : Type} [TopologicalSpace X] {K L : Set X}
    (i : CechCohomology.lesIndexType X K L) :
    CategoryTheory.Epi (SingularCohomology.restrictionCochainMap ℤ (ModuleCat.of ℤ ℤ)
      (CechCohomology.relNbhdInclusion i)) := by
  apply HomologicalComplex.epi_of_epi_f
  intro n
  let fIdx : ((TopCat.toSSet.{0}).obj (TopCat.of ↑i.V.1)).obj (Opposite.op ⦋n⦌) →
      ((TopCat.toSSet.{0}).obj (TopCat.of ↑i.U.1)).obj (Opposite.op ⦋n⦌) :=
    fun σ => ((TopCat.toSSet.{0}).map (CechCohomology.relNbhdInclusion i)).app (Opposite.op ⦋n⦌) σ
  have hfIdx : Function.Injective fIdx := by
    intro σ τ h
    letI : Mono (CechCohomology.relNbhdInclusion i) := relNbhdInclusion_mono i
    dsimp [fIdx, TopCat.toSSet, Presheaf.restrictedULiftYoneda] at h ⊢
    apply ULift.ext
    have h' : σ.down ≫ CechCohomology.relNbhdInclusion i =
        τ.down ≫ CechCohomology.relNbhdInclusion i := ULift.up.inj h
    exact (cancel_mono (CechCohomology.relNbhdInclusion i)).mp h'
  let cMap := (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat ℤ)).obj
    (ModuleCat.of ℤ ℤ)).map (CechCohomology.relNbhdInclusion i)).f n
  have hcMap : cMap = Limits.Sigma.map'
      (f := fun _ : ((TopCat.toSSet.{0}).obj (TopCat.of ↑i.U.1)).obj (Opposite.op ⦋n⦌) => ModuleCat.of ℤ ℤ)
      (g := fun _ : ((TopCat.toSSet.{0}).obj (TopCat.of ↑i.V.1)).obj (Opposite.op ⦋n⦌) => ModuleCat.of ℤ ℤ)
      fIdx (fun _ => 𝟙 (ModuleCat.of ℤ ℤ)) := rfl
  letI : IsSplitMono cMap := hcMap.symm ▸ sigmaMap'_splitMono fIdx hfIdx
  change CategoryTheory.Epi (((linearYoneda ℤ (ModuleCat ℤ)).obj (ModuleCat.of ℤ ℤ)).map cMap.op)
  exact epi_linearYoneda_map_op_of_splitMono cMap

/-- The restriction-of-cochains map associated to a relative neighborhood pair
is an epimorphism in the category of cochain complexes of `ℤ`-modules. -/
noncomputable def CechCohomology.cochainSES
    {X : Type} [TopologicalSpace X] {K L : Set X}
    (i : CechCohomology.lesIndexType X K L) :
    (CategoryTheory.ShortComplex.mk
      (CategoryTheory.Limits.kernel.ι
        (SingularCohomology.restrictionCochainMap ℤ (ModuleCat.of ℤ ℤ)
          (CechCohomology.relNbhdInclusion i)))
      (SingularCohomology.restrictionCochainMap ℤ (ModuleCat.of ℤ ℤ)
        (CechCohomology.relNbhdInclusion i))
      (CategoryTheory.Limits.kernel.condition _)).ShortExact := by
  letI : CategoryTheory.Abelian (CochainComplex (ModuleCat.{0} ℤ) ℕ) := inferInstance
  letI : CategoryTheory.Epi (SingularCohomology.restrictionCochainMap ℤ (ModuleCat.of ℤ ℤ)
    (CechCohomology.relNbhdInclusion i)) := restrictionCochainMap_epi i
  exact CategoryTheory.ShortComplex.ShortExact.mk
    (CategoryTheory.ShortComplex.exact_of_f_is_kernel _
      (CategoryTheory.Limits.kernelIsKernel _))

/-- Pointwise connecting homomorphism $H^p(V) \to H^{p+1}(U, V)$ associated to
`cochainSES i`. -/
noncomputable def CechCohomology.ptConnecting
    (X : Type) [TopologicalSpace X] (K L : Set X) (p : ℕ)
    (i : CechCohomology.lesIndexType X K L) :
    CechCohomology.absLFamily X K L p i →+ CechCohomology.relFamily X K L (p + 1) i :=
  ((CechCohomology.cochainSES i).δ p (p + 1) rfl).hom.toAddMonoidHom


/-- Definitional identification of `CechCohomRel X K L p` with the direct limit
of `relFamily`. -/
noncomputable def CechCohomology.eqvRel
    (X : Type) [TopologicalSpace X] (K L : Set X) (p : ℕ) :
    CechCohomology.CechCohomRel X K L p ≃+
    AddCommGroup.DirectLimit (CechCohomology.relFamily X K L p)
      (CechCohomology.relBond X K L p) :=
  AddEquiv.refl _


