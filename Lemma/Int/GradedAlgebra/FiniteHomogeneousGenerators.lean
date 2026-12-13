module
public import Initialize.Tactic.Attr.Basic
public import Structure.RingTheory.GradedAlgebra.MultigradedPolynomialModule


/--
[MultigradedPolynomialModule.exists_finset_homogeneous_generators](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/GradedAlgebra/FiniteHomogeneousGenerators.lean)
-/
@[path]
private lemma main
  [Field K] [AddCommGroup M] [Module K M]
  {n : ℕ} [Module (MvPolynomial (Fin n) K) M] [Module.Finite (MvPolynomial (Fin n) K) M]
  {g : MetaMathlibExt.MultigradedPolynomialModule K n M} :
-- imply
  ∃ s : Finset M,
    (∀ m ∈ s, ∃ α : Fin n →₀ Int, m ∈ g.component α) ∧
    Submodule.span (MvPolynomial (Fin n) K) (s : Set M) = ⊤ := by
-- proof
  classical
  let : DirectSum.Decomposition g.component :=
    g.decomposition
  obtain ⟨genCount, genFun, genSpan⟩ := (Module.Finite.exists_fin :
    ∃ (count : ℕ) (gen : Fin count → M),
      Submodule.span (MvPolynomial (Fin n) K) (Set.range gen) = ⊤)
  refine ⟨Finset.univ.biUnion (fun genIdx =>
    (DirectSum.decompose g.component (genFun genIdx)).support.image
      (fun deg =>
        ((DirectSum.decompose g.component (genFun genIdx)) deg : M))),
    ?_, ?_⟩
  ·
    intro homElem homMem
    rw [Finset.mem_biUnion] at homMem
    obtain ⟨genIdx, _, imageMem⟩ := homMem
    rw [Finset.mem_image] at imageMem
    obtain ⟨deg, _, rfl⟩ := imageMem
    exact ⟨deg, ((DirectSum.decompose g.component (genFun genIdx)) deg).property⟩
  ·
    have rangeSubset :
      Set.range genFun ⊆ ↑(Submodule.span (MvPolynomial (Fin n) K)
        (Finset.univ.biUnion (fun genIdx =>
          (DirectSum.decompose g.component (genFun genIdx)).support.image
            (fun deg =>
              ((DirectSum.decompose g.component (genFun genIdx)) deg :
                M))) : Set M)) := by
      intro genElem genRangeMem
      obtain ⟨genIdx, genIdxEq⟩ := genRangeMem
      rw [← genIdxEq,
        (DirectSum.sum_support_decompose g.component (genFun genIdx)).symm]
      apply Submodule.sum_mem
      intro deg degMem
      apply Submodule.subset_span
      rw [Finset.mem_coe, Finset.mem_biUnion]
      exact ⟨genIdx, Finset.mem_univ genIdx, Finset.mem_image.mpr ⟨deg, degMem, rfl⟩⟩
    have spanIneq :
      Submodule.span (MvPolynomial (Fin n) K) (Set.range genFun) ≤
        Submodule.span (MvPolynomial (Fin n) K)
          (Finset.univ.biUnion (fun genIdx =>
            (DirectSum.decompose g.component (genFun genIdx)).support.image
              (fun deg =>
                ((DirectSum.decompose g.component (genFun genIdx)) deg :
                  M))) : Set M) :=
      (Submodule.span_le).mpr rangeSubset
    rw [genSpan] at spanIneq
    exact eq_top_iff.mpr spanIneq


-- created on 2026-10-20
-- updated on 2026-12-14
