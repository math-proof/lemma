module
import all Def.v1.Atlas.Buildings.code.ChamberComplex.GalleryTypes.CoxeterProperties
public import Def.v1.Atlas.Buildings.code.ChamberComplex.Folding.Part3
public import Lemma.List.All.All_Imp_Imp.IsChain.Ne
public import Theorem.List.ImageGalleryStutters.is.GalleryStuttersUnderToFun
public import Lemma.Fin.Simple
public import Theorem.Set.EqSimpleDeletionImpliesCoxeterSystem.of.SatisfiesDeletionConditionGen.EqClosure_Range_Top.All_NeMul_1.All_EqMul_1
public import Def.v1.Atlas.Buildings.code.ChamberComplex.UniquenessBook
public import Def.v1.Atlas.Buildings.code.Building.CoxeterComplexFoldings
public import Theorem.Finset.Any_All_RightarrowIsMaximal_RightarrowEq_IsFacet.of.IsMaximal.IsFacet.All_RightarrowIsFacet__RightarrowIsMaximal_Any_And.All_RightarrowIsMaximal_Rightarrow_Rightarrow.All_Rightarrow.All_Any_And.All_RightarrowIsMaximal_All_Rightarrow
public import Theorem.v1.Atlas.Buildings.code.ChamberComplex.GalleryTypes.TitsForwardHelpers
public import Def.v1.Atlas.Buildings.code.ChamberComplex.GalleryTypes.CoxeterProperties.Part2
open scoped Classical


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/ChamberComplex/GalleryTypes/CoxeterProperties.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
variable {V : Type*} [DecidableEq V]


namespace ChamberComplex

/-- *Tits forward construction*: from a thin chamber complex with sufficient foldings, build a
generator set and labelling $\varphi : \text{chambers} \to W$ satisfying the involution, no-product,
surjectivity, deletion, bijectivity, adjacency-correspondence and facet-sharing properties — the
data needed to recognize $K$ as a Coxeter complex. -/
theorem tits_forward_construction
    (K : ChamberComplex V)
    (hThin : K.IsThin)
    (hSF : AptIsCoxeterProof.HasSufficientFoldings K) :
    ∃ (B : Type) (W : Type) (_ : Group W)
      (gen : B → W)
      (φ : Finset V → W),
      (∀ s, gen s * gen s = 1) ∧
      (∀ s t, s ≠ t → gen s * gen t ≠ 1) ∧
      (Subgroup.closure (Set.range gen) = ⊤) ∧
      (CoxeterSystemFromDeletion.SatisfiesDeletionConditionGen gen) ∧
      (∀ C, K.toSimplicialComplex.IsMaximal C →
        ∀ D, K.toSimplicialComplex.IsMaximal D → φ C = φ D → C = D) ∧
      (∀ w : W, ∃ C, K.toSimplicialComplex.IsMaximal C ∧ φ C = w) ∧
      (∀ C C', K.toSimplicialComplex.Adjacent C C' →
        ∃ s, φ C' = φ C * gen s) ∧
      (∀ C C' s, K.toSimplicialComplex.IsMaximal C →
        K.toSimplicialComplex.IsMaximal C' →
        φ C' = φ C * gen s → K.toSimplicialComplex.Adjacent C C') ∧
      (∀ F C, K.toSimplicialComplex.IsFacet F C →
        K.toSimplicialComplex.IsMaximal C →
        ∃ D, D ≠ C ∧ K.toSimplicialComplex.IsMaximal D ∧
          K.toSimplicialComplex.IsFacet F D) := by sorry

/-- Converse of the characterization: a thin chamber complex with sufficient foldings is a
Coxeter complex. -/
theorem thinWithFoldings_isCoxeterComplex
    {V : Type*} [DecidableEq V] (K : ChamberComplex V) :
    K.IsThin → AptIsCoxeterProof.HasSufficientFoldings K → IsCoxeterComplex K := by
  intro hThin hSF

  obtain ⟨B, W, instW, gen, φ_W, hgen_inv, hgen_ne, hgen_surj, hDel,
          hinj, hsurj, hadj_fwd, hadj_bwd, hfacet⟩ :=
    ChamberComplex.tits_forward_construction K hThin hSF

  letI := instW
  let cs := CoxeterSystemFromDeletion.deletion_implies_coxeter_system
    gen hgen_inv hgen_ne hgen_surj hDel
  let M := CoxeterSystemFromDeletion.deletionCoxeterMatrix gen hgen_inv hgen_ne

  let φ' : Finset V → M.Group := fun C => cs.mulEquiv (φ_W C)

  refine ⟨B, M, φ', ?_, ?_, ?_, ?_, ?_⟩
  ·
    intro C hCmax D hDmax hφ'eq
    have hφeq : φ_W C = φ_W D := cs.mulEquiv.injective hφ'eq
    exact hinj C hCmax D hDmax hφeq
  ·
    intro w
    obtain ⟨C, hCmax, hφC⟩ := hsurj (cs.mulEquiv.symm w)
    exact ⟨C, hCmax, by simp [φ', hφC]⟩
  ·
    intro C C' hadj_CC'
    obtain ⟨s, hs⟩ := hadj_fwd C C' hadj_CC'
    constructor
    ·
      intro heq
      have : φ_W C = φ_W C' := cs.mulEquiv.injective heq
      exact hadj_CC'.2.2.1 (hinj C hadj_CC'.1 C' hadj_CC'.2.1 this)
    ·
      use s
      show cs.mulEquiv (φ_W C') = cs.mulEquiv (φ_W C) * M.toCoxeterSystem.simple s
      rw [hs, map_mul, CoxeterSystemFromDeletion.deletion_coxeter_mulEquiv_gen
        gen hgen_inv hgen_ne hgen_surj hDel s]
  ·
    intro C C' hCmax hC'max hadj_grp
    obtain ⟨_, i, hi⟩ := hadj_grp


    have hgen_eq := CoxeterSystemFromDeletion.deletion_coxeter_mulEquiv_gen
      gen hgen_inv hgen_ne hgen_surj hDel i
    have hW : φ_W C' = φ_W C * gen i := by
      apply cs.mulEquiv.injective
      rw [map_mul, hgen_eq]
      exact hi
    exact hadj_bwd C C' i hCmax hC'max hW
  ·
    exact hfacet

end ChamberComplex
