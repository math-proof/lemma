module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.EllipticCurves.code.Lattice.Part2
open Complex Module ZSpan Set ComplexLattice
open Pointwise
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[linearIndependent](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Lattice.lean)
-/
@[path]
private lemma main
  {L : ComplexLattice} :
-- imply
  LinearIndependent ℝ ![L.ω₁, L.ω₂] :=
-- proof
  L.indep


variable (L : ComplexLattice)


/--
[linearIndependent](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Lattice.lean)
-/
public abbrev linearIndependent := @_root_.main
/--
[ω₁_mem](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Lattice.lean)
-/
@[path]
private lemma ω₁_mem_path : L.ω₁ ∈ L.lattice :=
  L.ω₁_mem_lattice


variable (L : ComplexLattice)


/--
[ω₁_mem](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Lattice.lean)
-/
public abbrev ω₁_mem := @_root_.ω₁_mem_path
/--
[ω₂_mem](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Lattice.lean)
-/
@[path]
private lemma ω₂_mem_path : L.ω₂ ∈ L.lattice :=
  L.ω₂_mem_lattice


/--
[ω₂_mem](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Lattice.lean)
-/
public abbrev ω₂_mem := @_root_.ω₂_mem_path


/--
[finrank_eq_two](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Lattice.lean)
-/
@[path]
private lemma finrank_eq_two_path
  {L : ComplexLattice} :
-- imply
  finrank ℤ L.lattice = 2 :=
-- proof
  L.finrank_lattice


/--
[finrank_eq_two](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Lattice.lean)
-/
public abbrev finrank_eq_two := @_root_.finrank_eq_two_path


/--
[isClosed](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Lattice.lean)
-/
@[path]
private lemma isClosed_path
  {L : ComplexLattice} :
-- imply
  IsClosed (L.lattice : Set ℂ) :=
-- proof
  L.isClosed_lattice


/--
[isClosed](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Lattice.lean)
-/
public abbrev isClosed := @_root_.isClosed_path


/--
[linearIndependent_int](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Lattice.lean)
-/
@[path]
private lemma linearIndependent_int_path
  {L : ComplexLattice} :
-- imply
  ∀ (a b : ℤ), a • L.ω₁ + b • L.ω₂ = 0 → a = 0 ∧ b = 0 := by
-- proof
  intro a b h
  have hli := LinearIndependent.pair_iff.mp (main (L := L)) (a : ℝ) (b : ℝ)
  rw [Int.cast_smul_eq_zsmul ℝ, Int.cast_smul_eq_zsmul ℝ] at hli
  obtain ⟨ha, hb⟩ := hli h
  exact ⟨by exact_mod_cast ha, by exact_mod_cast hb⟩


/--
[linearIndependent_int](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Lattice.lean)
-/
public abbrev linearIndependent_int := @_root_.linearIndependent_int_path


/--
[isHomothetic_refl](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Lattice.lean)
-/
@[path]
private lemma isHomothetic_refl_path
  {L : ComplexLattice} :
-- imply
  IsHomothetic L L :=
-- proof
  ⟨1, one_ne_zero, (one_smul ℂ (L.lattice : Set ℂ)).symm⟩


/--
[isHomothetic_refl](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Lattice.lean)
-/
public abbrev isHomothetic_refl := @_root_.isHomothetic_refl_path


/--
[isHomothetic_symm](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Lattice.lean)
-/
@[path]
private lemma isHomothetic_symm_path
  {L L' : ComplexLattice}
-- given
  (h : IsHomothetic L L') :
-- imply
  IsHomothetic L' L := by
-- proof
  obtain ⟨c, hc, hcL⟩ := h
  exact ⟨c⁻¹, inv_ne_zero hc, by rw [hcL, inv_smul_smul₀ hc]⟩


/--
[isHomothetic_symm](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Lattice.lean)
-/
public abbrev isHomothetic_symm := @_root_.isHomothetic_symm_path


/--
[isHomothetic_trans](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Lattice.lean)
-/
@[path]
private lemma isHomothetic_trans_path
  {L₁ L₂ L₃ : ComplexLattice}
-- given
  (h₁₂ : IsHomothetic L₁ L₂)
  (h₂₃ : IsHomothetic L₂ L₃) :
-- imply
  IsHomothetic L₁ L₃ := by
-- proof
  obtain ⟨c₁, hc₁, hc₁L⟩ := h₁₂
  obtain ⟨c₂, hc₂, hc₂L⟩ := h₂₃
  exact ⟨c₂ * c₁, mul_ne_zero hc₂ hc₁, by rw [hc₂L, hc₁L, smul_smul]⟩


/--
[isHomothetic_trans](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Lattice.lean)
-/
public abbrev isHomothetic_trans := @_root_.isHomothetic_trans_path


/--
[isHomothetic_equivalence](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Lattice.lean)
-/
@[path]
private lemma isHomothetic_equivalence_path :
-- imply
  Equivalence IsHomothetic :=
-- proof
  ⟨fun _ => isHomothetic_refl_path, isHomothetic_symm_path, isHomothetic_trans_path⟩


/--
[isHomothetic_equivalence](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Lattice.lean)
-/
public abbrev isHomothetic_equivalence := @_root_.isHomothetic_equivalence_path


/--
[discriminantLattice_def](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Lattice.lean)
-/
@[path]
private lemma discriminantLattice_def_path
  {L : ComplexLattice} :
-- imply
  L.discriminantLattice = L.g₂ ^ 3 - 27 * L.g₃ ^ 2 :=
-- proof
  rfl


/--
[discriminantLattice_def](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Lattice.lean)
-/
public abbrev discriminantLattice_def := @_root_.discriminantLattice_def_path


/--
[jInvariantLattice_def](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Lattice.lean)
-/
@[path]
private lemma jInvariantLattice_def_path
  {L : ComplexLattice} :
-- imply
  L.jInvariantLattice = 1728 * L.g₂ ^ 3 / (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) :=
-- proof
  rfl


/--
[jInvariantLattice_def](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Lattice.lean)
-/
public abbrev jInvariantLattice_def := @_root_.jInvariantLattice_def_path


/--
[fundamentalParallelogram_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Lattice.lean)
-/
@[path]
private lemma fundamentalParallelogram_zero_path
  {L : ComplexLattice} :
-- imply
  fundamentalParallelogram L 0 = ZSpan.fundamentalDomain L.basis := by
-- proof
  simp [fundamentalParallelogram]


/--
[fundamentalParallelogram_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Lattice.lean)
-/
public abbrev fundamentalParallelogram_zero := @_root_.fundamentalParallelogram_zero_path


/--
[basis_repr_omega](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Lattice.lean)
-/
@[path]
private lemma basis_repr_omega_path
  {L : ComplexLattice}
  {t₁ t₂ : ℝ}
  {i : Fin 2} :
-- imply
  L.basis.repr (t₁ • L.ω₁ + t₂ • L.ω₂) i = ![t₁, t₂] i := by
-- proof
  rw [show t₁ • L.ω₁ + t₂ • L.ω₂ = t₁ • L.basis 0 + t₂ • L.basis 1 from by simp]
  simp only [map_add, map_smul, Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.add_apply, Finsupp.single_apply]
  fin_cases i <;>
    simp [show (1 : Fin 2) ≠ 0 from by decide, show (0 : Fin 2) ≠ 1 from by decide]


/--
[basis_repr_omega](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Lattice.lean)
-/
public abbrev basis_repr_omega := @_root_.basis_repr_omega_path


/--
[mem_fundamentalParallelogram_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Lattice.lean)
-/
@[path]
private lemma mem_fundamentalParallelogram_iff_path
  {L : ComplexLattice}
  {α z : ℂ} :
-- imply
  z ∈ fundamentalParallelogram L α ↔ ∃ t₁ t₂ : ℝ, 0 ≤ t₁ ∧ t₁ < 1 ∧ 0 ≤ t₂ ∧ t₂ < 1 ∧ z = α + t₁ • L.ω₁ + t₂ • L.ω₂ := by
-- proof
  simp only [fundamentalParallelogram, Set.mem_image, ZSpan.mem_fundamentalDomain]
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨L.basis.repr w 0, L.basis.repr w 1, ?_⟩
    have h0 := hw 0; have h1 := hw 1
    simp only [Set.mem_Ico] at h0 h1
    refine ⟨h0.1, h0.2, h1.1, h1.2, ?_⟩
    have decomp : w = L.basis.repr w 0 • L.ω₁ + L.basis.repr w 1 • L.ω₂ := by
      have h := L.basis.sum_repr w
      rw [Fin.sum_univ_two, L.basis_zero, L.basis_one] at h
      exact h.symm
    conv_lhs => rw [decomp]
    ring
  · rintro ⟨t₁, t₂, ht₁0, ht₁1, ht₂0, ht₂1, rfl⟩
    refine ⟨t₁ • L.ω₁ + t₂ • L.ω₂, fun i => ?_, by ring⟩
    rw [basis_repr_omega_path (L := L)]
    fin_cases i <;> simp <;> constructor <;> linarith


/--
[mem_fundamentalParallelogram_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Lattice.lean)
-/
public abbrev mem_fundamentalParallelogram_iff := @_root_.mem_fundamentalParallelogram_iff_path


/--
[mem_lattice_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Lattice.lean)
-/
@[path]
private lemma mem_lattice_iff_eq_path
  {L : ComplexLattice}
  {x : ℂ} :
-- imply
  x ∈ L.lattice ↔ ∃ n₁ n₂ : ℤ, (n₁ : ℂ) * L.ω₁ + (n₂ : ℂ) * L.ω₂ = x := by
-- proof
  apply ComplexLattice.mem_lattice_iff L


-- created on 2026-10-23
-- updated on 2026-12-30