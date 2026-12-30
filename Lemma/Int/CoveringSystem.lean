module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.CoveringSystem
open Pointwise
open CoveringSystem
open Int
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[iUnion_cosets](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/CoveringSystem.lean)
-/
@[path]
private lemma main
  [CommSemiring R]
  {c : CoveringSystem R} :
-- imply
  ⋃ i, c.coset i = Set.univ :=
-- proof
  c.unionCovers


/--
[iUnion_cosets](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/CoveringSystem.lean)
-/
public abbrev CoveringSystem.iUnion_cosets := @_root_.main



/--
[indexedCoveringClasses_isCoveringSystem_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/CoveringSystem.lean)
-/
@[path]
private lemma indexedCoveringClasses_isCoveringSystem_iff_path
  {k : ℕ}
  {moduli : Fin k → ℕ}
  {residues : Fin k → ℤ} :
-- imply
  IsCoveringSystem (indexedCoveringClasses moduli residues) ↔
      ∀ z : ℤ, ∃ i, z ≡ residues i [ZMOD (moduli i : ℤ)] := by
-- proof
  unfold IsCoveringSystem indexedCoveringClasses
  constructor
  · intro h z
    obtain ⟨c, hc, hcov⟩ := h z
    rw [Finset.mem_image] at hc
    obtain ⟨i, _, rfl⟩ := hc
    exact ⟨i, hcov⟩
  · intro h z
    obtain ⟨i, hi⟩ := h z
    exact ⟨(residues i, moduli i),
      Finset.mem_image_of_mem _ (Finset.mem_univ i), hi⟩


-- created on 2026-10-20
-- updated on 2026-12-30