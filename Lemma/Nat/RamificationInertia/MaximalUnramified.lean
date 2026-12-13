module
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.RamificationInertia.MaximalUnramified
open IntermediateField


public abbrev IntermediateField.le_maximalUnramifiedSubextension
  [CommRing A] [Field K] [Field L] [Algebra A K] [Algebra A L] [Algebra K L] [IsScalarTower A K L]
  {E : IntermediateField K L}
-- given
  (hE : IsFiniteUnramified A E) :
-- imply
  E ≤ maximalUnramifiedSubextension A K L :=
-- proof
  le_iSup_of_le E (le_iSup_of_le hE le_rfl)

/--
[le_maximalUnramifiedSubextension](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/RamificationInertia/MaximalUnramified.lean)
-/
@[path]
private lemma main
  [CommRing A] [Field K] [Field L] [Algebra A K] [Algebra A L] [Algebra K L] [IsScalarTower A K L]
  {E : IntermediateField K L}
-- given
  (hE : IsFiniteUnramified A E) :
-- imply
  E ≤ maximalUnramifiedSubextension A K L :=
-- proof
  IntermediateField.le_maximalUnramifiedSubextension hE


public abbrev IntermediateField.maximalUnramifiedSubextension_le_iff
  [CommRing A] [Field K] [Field L] [Algebra A K] [Algebra A L] [Algebra K L] [IsScalarTower A K L]
  {F : IntermediateField K L} :
-- imply
  maximalUnramifiedSubextension A K L ≤ F ↔
    ∀ E : IntermediateField K L, IsFiniteUnramified A E → E ≤ F := by
-- proof
  constructor
  ·
    intro h E hE
    exact (IntermediateField.le_maximalUnramifiedSubextension hE).trans h
  ·
    intro h
    unfold maximalUnramifiedSubextension
    apply iSup_le
    intro E
    apply iSup_le
    intro hE
    exact h E hE

/--
[maximalUnramifiedSubextension_le_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/RamificationInertia/MaximalUnramified.lean)
-/
@[path]
private lemma maximalUnramifiedSubextension_le_iff_path
  [CommRing A] [Field K] [Field L] [Algebra A K] [Algebra A L] [Algebra K L] [IsScalarTower A K L]
  {F : IntermediateField K L} :
-- imply
  maximalUnramifiedSubextension A K L ≤ F ↔
    ∀ E : IntermediateField K L, IsFiniteUnramified A E → E ≤ F :=
-- proof
  IntermediateField.maximalUnramifiedSubextension_le_iff


public abbrev IntermediateField.IsFiniteUnramified.map
  [CommRing A] [Field K] [Field L] [Algebra A K] [Algebra A L] [Algebra K L] [IsScalarTower A K L]
  {E : IntermediateField K L}
-- given
  (hE : IsFiniteUnramified A E)
  (σ : L ≃ₐ[K] L) :
-- imply
  IsFiniteUnramified A (E.map σ.toAlgHom) := by
-- proof
  obtain ⟨hfin, hunr⟩ := hE
  constructor
  ·
    exact LinearEquiv.finiteDimensional
      (E.intermediateFieldMap σ).toLinearEquiv
  ·
    let e : E ≃ₐ[A] E.map (σ : L →ₐ[K] L) :=
      (E.intermediateFieldMap σ).restrictScalars A
    exact Algebra.FormallyUnramified.of_equiv e.mapIntegralClosure

/--
[IsFiniteUnramified.map](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/RamificationInertia/MaximalUnramified.lean)
-/
@[path]
private lemma isFiniteUnramified_map_path
  [CommRing A] [Field K] [Field L] [Algebra A K] [Algebra A L] [Algebra K L] [IsScalarTower A K L]
  {E : IntermediateField K L}
-- given
  (hE : IsFiniteUnramified A E)
  (σ : L ≃ₐ[K] L) :
-- imply
  IsFiniteUnramified A (E.map σ.toAlgHom) :=
-- proof
  IntermediateField.IsFiniteUnramified.map hE σ


public abbrev IntermediateField.map_maximalUnramifiedSubextension_le
  [CommRing A] [Field K] [Field L] [Algebra A K] [Algebra A L] [Algebra K L] [IsScalarTower A K L]
-- given
  (σ : L ≃ₐ[K] L) :
-- imply
  (maximalUnramifiedSubextension A K L).map σ.toAlgHom ≤
    maximalUnramifiedSubextension A K L := by
-- proof
  unfold maximalUnramifiedSubextension
  rw [IntermediateField.map_iSup]
  apply iSup_le
  intro E
  rw [IntermediateField.map_iSup]
  apply iSup_le
  intro hE
  exact IntermediateField.le_maximalUnramifiedSubextension (hE.map σ)

/--
[map_maximalUnramifiedSubextension_le](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/RamificationInertia/MaximalUnramified.lean)
-/
@[path]
private lemma map_maximalUnramifiedSubextension_le_path
  [CommRing A] [Field K] [Field L] [Algebra A K] [Algebra A L] [Algebra K L] [IsScalarTower A K L]
-- given
  (σ : L ≃ₐ[K] L) :
-- imply
  (maximalUnramifiedSubextension A K L).map σ.toAlgHom ≤
    maximalUnramifiedSubextension A K L :=
-- proof
  IntermediateField.map_maximalUnramifiedSubextension_le σ


public abbrev IntermediateField.map_maximalUnramifiedSubextension
  [CommRing A] [Field K] [Field L] [Algebra A K] [Algebra A L] [Algebra K L] [IsScalarTower A K L]
-- given
  (σ : L ≃ₐ[K] L) :
-- imply
  (maximalUnramifiedSubextension A K L).map σ.toAlgHom =
    maximalUnramifiedSubextension A K L := by
-- proof
  apply le_antisymm
  ·
    exact IntermediateField.map_maximalUnramifiedSubextension_le σ
  ·
    intro x hx
    rw [IntermediateField.mem_map]
    refine ⟨σ.symm x, ?_, by simp⟩
    apply IntermediateField.map_maximalUnramifiedSubextension_le σ.symm
    rw [IntermediateField.mem_map]
    exact ⟨x, hx, by simp⟩

/--
[map_maximalUnramifiedSubextension](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/RamificationInertia/MaximalUnramified.lean)
-/
@[path]
private lemma map_maximalUnramifiedSubextension_path
  [CommRing A] [Field K] [Field L] [Algebra A K] [Algebra A L] [Algebra K L] [IsScalarTower A K L]
-- given
  (σ : L ≃ₐ[K] L) :
-- imply
  (maximalUnramifiedSubextension A K L).map σ.toAlgHom =
    maximalUnramifiedSubextension A K L :=
-- proof
  IntermediateField.map_maximalUnramifiedSubextension σ


-- created on 2026-10-20
-- updated on 2026-12-14
