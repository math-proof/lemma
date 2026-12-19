module
public import Def.v1.Atlas.EllipticCurves.code.EisensteinSeries
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open Complex ComplexLattice
open scoped UpperHalfPlane
open ComplexLattice Pointwise


/--
[eisensteinSeries_def](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/EisensteinSeries.lean)
-/
@[path]
private lemma main
  {L : ComplexLattice}
  {k : ℕ} :
-- imply
  L.eisensteinSeries k = ∑' l : L.lattice, ((↑l : ℂ) ^ k)⁻¹ :=
-- proof
  rfl

/--
[hasSum_eisensteinSeries](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/EisensteinSeries.lean)
-/
@[path]
private lemma hasSum_eisensteinSeries_path
  {L : ComplexLattice}
  {k : ℕ}
-- given
  (h : 2 < k) :
-- imply
  HasSum (fun l : L.lattice ↦ ((↑l : ℂ) ^ k)⁻¹) (L.eisensteinSeries k) := by
-- proof
  have h := L.hasSum_sumInvPow 0 h
  simp only [sub_zero] at h
  rwa [congrFun L.sumInvPow_zero k] at h

/--
[summable_eisensteinSeries](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/EisensteinSeries.lean)
-/
@[path]
private lemma summable_eisensteinSeries_path
  {L : ComplexLattice}
  {k : ℕ}
-- given
  (h : 2 < k) :
-- imply
  Summable (fun l : L.lattice ↦ ((↑l : ℂ) ^ k)⁻¹) :=
-- proof
  (hasSum_eisensteinSeries_path h).summable

/--
[summable_norm_eisensteinSeries](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/EisensteinSeries.lean)
-/
@[path]
private lemma summable_norm_eisensteinSeries_path
  {L : ComplexLattice}
  {k : ℕ}
-- given
  (h : 2 < k) :
-- imply
  Summable (fun l : L.lattice ↦ ‖((↑l : ℂ) ^ k)⁻¹‖) :=
-- proof
  (summable_eisensteinSeries_path h).norm

@[path]
private lemma g₂_eq_path {L : ComplexLattice} :
-- imply
  L.g₂ = 60 * L.eisensteinSeries 4 :=
-- proof
  rfl

@[path]
private lemma g₃_eq_path {L : ComplexLattice} :
-- imply
  L.g₃ = 140 * L.eisensteinSeries 6 :=
-- proof
  rfl

@[path]
private noncomputable def g₂Function_path (τ : ℍ) : ℂ :=
  (ComplexLattice.ofUpperHalfPlane τ).g₂

@[path]
private noncomputable def g₃Function_path (τ : ℍ) : ℂ :=
  (ComplexLattice.ofUpperHalfPlane τ).g₃

@[path]
private noncomputable def g₂Ext_path (z : ℂ) : ℂ :=
  if h : 0 < z.im then g₂Function_path ⟨z, h⟩ else 0

@[path]
private noncomputable def g₃Ext_path (z : ℂ) : ℂ :=
  if h : 0 < z.im then g₃Function_path ⟨z, h⟩ else 0

/--
[lattice_ofUpperHalfPlane_eq_addOne](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/EisensteinSeries.lean)
-/
@[path]
private lemma lattice_ofUpperHalfPlane_eq_addOne_path
  {τ : ℍ} :
-- imply
  (ofUpperHalfPlane τ).lattice = (ofUpperHalfPlane τ.addOne).lattice := by
-- proof
  ext x
  simp only [mem_lattice_iff, UpperHalfPlane.addOne]
  simp only [ofUpperHalfPlane, mk']
  constructor
  ·
    rintro ⟨n₁, n₂, rfl⟩
    exact ⟨n₁ - n₂, n₂, by push_cast; ring⟩
  ·
    rintro ⟨n₁, n₂, rfl⟩
    exact ⟨n₁ + n₂, n₂, by push_cast; ring⟩

/--
[isHomothetic_ofUpperHalfPlane_negInv](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/EisensteinSeries.lean)
-/
@[path]
private lemma isHomothetic_ofUpperHalfPlane_negInv_path
  {τ : ℍ} :
-- imply
  IsHomothetic (ofUpperHalfPlane τ) (ofUpperHalfPlane τ.negInv) := by
-- proof
  have hτne : (τ : ℂ) ≠ 0 := by
    intro h; have := τ.2; rw [h] at this; simp at this
  refine ⟨(τ : ℂ)⁻¹, inv_ne_zero hτne, ?_⟩
  ext x
  simp only [Set.mem_smul_set]
  constructor
  ·
    intro hx
    rw [SetLike.mem_coe, mem_lattice_iff] at hx
    obtain ⟨n₁, n₂, rfl⟩ := hx
    refine ⟨(-n₂ : ℂ) * 1 + (n₁ : ℂ) * (τ : ℂ), ?_, ?_⟩
    ·
      rw [SetLike.mem_coe, mem_lattice_iff]
      exact ⟨-n₂, n₁, by simp [ofUpperHalfPlane, mk']⟩
    ·
      simp only [smul_eq_mul, ofUpperHalfPlane, mk', UpperHalfPlane.negInv]
      field_simp
      ring
  ·
    rintro ⟨y, hy, rfl⟩
    rw [SetLike.mem_coe, mem_lattice_iff] at hy
    obtain ⟨n₁, n₂, rfl⟩ := hy
    rw [SetLike.mem_coe, mem_lattice_iff]
    refine ⟨n₂, -n₁, ?_⟩
    simp only [smul_eq_mul, Int.cast_neg, ofUpperHalfPlane, mk', UpperHalfPlane.negInv]
    field_simp
    ring

/--
[ComplexLattice.jInvariantLattice_eq_of_lattice_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/EisensteinSeries.lean)
-/
@[path]
private lemma jInvariantLattice_eq_of_lattice_eq_path
  {L L' : ComplexLattice}
-- given
  (h : L.lattice = L'.lattice) :
-- imply
  L.jInvariantLattice = L'.jInvariantLattice := by
-- proof
  have hG : ∀ k, L.G k = L'.G k := by
    intro k
    show ∑' l : L.lattice, ((l : ℂ) ^ k)⁻¹ = ∑' l : L'.lattice, ((l : ℂ) ^ k)⁻¹
    rw [h]
  have hg₂ : L.g₂ = L'.g₂ := by
    rw [g₂_eq_path, g₂_eq_path]; exact congrArg (60 * ·) (hG 4)
  have hg₃ : L.g₃ = L'.g₃ := by
    rw [g₃_eq_path, g₃_eq_path]; exact congrArg (140 * ·) (hG 6)
  have hΔ : L.discriminantLattice = L'.discriminantLattice := by
    simp only [discriminantLattice_def, hg₂, hg₃]
  unfold jInvariantLattice
  rw [hg₂, hΔ]

/--
[ComplexLattice.jInvariantLattice_eq_of_isHomothetic](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/EisensteinSeries.lean)
-/
@[path]
private lemma jInvariantLattice_eq_of_isHomothetic_path
  {L L' : ComplexLattice}
-- given
  (h : IsHomothetic L L') :
-- imply
  L'.jInvariantLattice = L.jInvariantLattice := by
-- proof
  obtain ⟨c, hc, hlat⟩ := h
  have hfwd : ∀ (l' : L'.lattice), c⁻¹ * (l' : ℂ) ∈ L.lattice := by
    intro l'
    have hl' : (l' : ℂ) ∈ (L'.lattice : Set ℂ) := l'.2
    rw [hlat] at hl'
    obtain ⟨w, hw, hwval⟩ := hl'
    have : (l' : ℂ) = c * w := by rw [← hwval]; simp [smul_eq_mul]
    rwa [this, show c⁻¹ * (c * w) = w by field_simp]
  have hbwd : ∀ (l : L.lattice), c * (l : ℂ) ∈ L'.lattice := by
    intro l
    have hl : (l : ℂ) ∈ (L.lattice : Set ℂ) := l.2
    have : c * (l : ℂ) ∈ (L'.lattice : Set ℂ) := by
      rw [hlat]; exact ⟨(l : ℂ), hl, by simp [smul_eq_mul]⟩
    exact this
  let hequiv : L'.lattice ≃ L.lattice :=
    ⟨fun l' => ⟨c⁻¹ * (l' : ℂ), hfwd l'⟩,
    fun l => ⟨c * (l : ℂ), hbwd l⟩,
    fun l' => Subtype.ext (by field_simp),
    fun l => Subtype.ext (by field_simp)⟩
  have hG : ∀ k, L'.eisensteinSeries k = c⁻¹ ^ k * L.eisensteinSeries k := by
    intro k
    simp only [main]
    rw [← Equiv.tsum_eq hequiv, ← tsum_mul_left]
    congr 1; ext l'
    simp only [hequiv, Equiv.coe_fn_mk]
    rw [mul_pow, mul_inv, inv_pow, inv_inv, inv_mul_cancel_left₀ (pow_ne_zero k hc)]
  have hg₂ : L'.g₂ = c⁻¹ ^ 4 * L.g₂ := by
    rw [g₂_eq_path, g₂_eq_path, hG 4]; ring
  have hg₃ : L'.g₃ = c⁻¹ ^ 6 * L.g₃ := by
    rw [g₃_eq_path, g₃_eq_path, hG 6]; ring
  simp only [jInvariantLattice_def, hg₂, hg₃]
  have hc_ne : c⁻¹ ^ 12 ≠ 0 := pow_ne_zero _ (inv_ne_zero hc)
  have hnum : 1728 * (c⁻¹ ^ 4 * L.g₂) ^ 3 = c⁻¹ ^ 12 * (1728 * L.g₂ ^ 3) := by ring
  have hden : (c⁻¹ ^ 4 * L.g₂) ^ 3 - 27 * (c⁻¹ ^ 6 * L.g₃) ^ 2 =
    c⁻¹ ^ 12 * (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ hc_ne]

/--
[jFunction_add_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/EisensteinSeries.lean)
-/
@[path]
private lemma jFunction_add_one_path
  {τ : ℍ} :
-- imply
  jFunction τ.addOne = jFunction τ := by
-- proof
  unfold jFunction
  exact (jInvariantLattice_eq_of_lattice_eq_path
    (lattice_ofUpperHalfPlane_eq_addOne_path (τ := τ))).symm

/--
[jFunction_neg_inv](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/EisensteinSeries.lean)
-/
@[path]
private lemma jFunction_neg_inv_path
  {τ : ℍ} :
-- imply
  jFunction τ.negInv = jFunction τ := by
-- proof
  unfold jFunction
  exact jInvariantLattice_eq_of_isHomothetic_path
    (isHomothetic_ofUpperHalfPlane_negInv_path (τ := τ))

/--
Upstream states this as `sorry`: holomorphy of `τ ↦ ∑'_{m,n} (m + n τ)⁻⁴` on the upper half plane
requires local uniform convergence of the Eisenstein series, which is not yet formalized.
-/
@[path]
private lemma g₂Ext_differentiableOn_path :
-- imply
  DifferentiableOn ℂ g₂Ext_path {z : ℂ | 0 < z.im} := by
-- proof
  sorry

/--
Same as `g₂Ext_differentiableOn`, for weight 6; upstream states this as `sorry`.
-/
@[path]
private lemma g₃Ext_differentiableOn_path :
-- imply
  DifferentiableOn ℂ g₃Ext_path {z : ℂ | 0 < z.im} := by
-- proof
  sorry

/--
Nonvanishing of the discriminant of a lattice; upstream states this as `sorry`
(it amounts to the three half-period values of `℘` being pairwise distinct).
-/
@[path]
private lemma discriminantLattice_ne_zero'_path
-- given
  (L : ComplexLattice) :
-- imply
  L.discriminantLattice ≠ 0 := by
-- proof
  sorry

/--
[jFunction_ext_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/EisensteinSeries.lean)
-/
@[path]
private lemma jFunction_ext_eq_path
  {z : ℂ}
-- given
  (h : 0 < z.im) :
-- imply
  (if h : 0 < z.im then jFunction ⟨z, h⟩ else 0) =
    1728 * g₂Ext_path z ^ 3 / (g₂Ext_path z ^ 3 - 27 * g₃Ext_path z ^ 2) := by
-- proof
  simp only [h, dite_true, g₂Ext_path, g₃Ext_path, jFunction, ComplexLattice.jInvariantLattice,
    ComplexLattice.discriminantLattice, g₂Function_path, g₃Function_path]

/--
[discriminant_ext_ne_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/EisensteinSeries.lean)
-/
@[path]
private lemma discriminant_ext_ne_zero_path
  {z : ℂ}
-- given
  (h : 0 < z.im) :
-- imply
  g₂Ext_path z ^ 3 - 27 * g₃Ext_path z ^ 2 ≠ 0 := by
-- proof
  simp only [g₂Ext_path, g₃Ext_path, h, dite_true, g₂Function_path, g₃Function_path]
  exact discriminantLattice_ne_zero'_path (ComplexLattice.ofUpperHalfPlane ⟨z, h⟩)

/--
[jFunction_holomorphic](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/EisensteinSeries.lean)
-/
@[path]
private lemma jFunction_holomorphic_path :
-- imply
  DifferentiableOn ℂ (fun z : ℂ => if h : 0 < z.im then jFunction ⟨z, h⟩ else 0)
    {z : ℂ | 0 < z.im} := by
-- proof
  have hg₂ := g₂Ext_differentiableOn_path
  have hg₃ := g₃Ext_differentiableOn_path
  have hj : DifferentiableOn ℂ
    (fun z => 1728 * g₂Ext_path z ^ 3 / (g₂Ext_path z ^ 3 - 27 * g₃Ext_path z ^ 2))
    {z : ℂ | 0 < z.im} := by
    apply DifferentiableOn.div
    · exact (differentiableOn_const 1728).mul (hg₂.pow 3)
    · exact (hg₂.pow 3).sub ((differentiableOn_const 27).mul (hg₃.pow 2))
    ·
      intro z hz
      exact discriminant_ext_ne_zero_path hz
  exact hj.congr (fun z hz => jFunction_ext_eq_path hz)

/--
[eisensteinSeries_def](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/EisensteinSeries.lean)
-/
public abbrev ComplexLattice.eisensteinSeries_def
  {L : ComplexLattice}
  {k : ℕ} :
-- imply
  L.eisensteinSeries k = ∑' l : L.lattice, ((↑l : ℂ) ^ k)⁻¹ :=
  main

/--
[hasSum_eisensteinSeries](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/EisensteinSeries.lean)
-/
public abbrev ComplexLattice.hasSum_eisensteinSeries
  {L : ComplexLattice}
  {k : ℕ}
-- given
  (hk : 2 < k) :
-- imply
  HasSum (fun l : L.lattice ↦ ((↑l : ℂ) ^ k)⁻¹) (L.eisensteinSeries k) :=
  hasSum_eisensteinSeries_path hk

/--
[summable_eisensteinSeries](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/EisensteinSeries.lean)
-/
public abbrev ComplexLattice.summable_eisensteinSeries
  {L : ComplexLattice}
  {k : ℕ}
-- given
  (hk : 2 < k) :
-- imply
  Summable (fun l : L.lattice ↦ ((↑l : ℂ) ^ k)⁻¹) :=
  summable_eisensteinSeries_path hk

/--
[summable_norm_eisensteinSeries](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/EisensteinSeries.lean)
-/
public abbrev ComplexLattice.summable_norm_eisensteinSeries
  {L : ComplexLattice}
  {k : ℕ}
-- given
  (hk : 2 < k) :
-- imply
  Summable (fun l : L.lattice ↦ ‖((↑l : ℂ) ^ k)⁻¹‖) :=
  summable_norm_eisensteinSeries_path hk

public abbrev ComplexLattice.g₂_eq {L : ComplexLattice} :
  L.g₂ = 60 * L.eisensteinSeries 4 :=
  g₂_eq_path

public abbrev ComplexLattice.g₃_eq {L : ComplexLattice} :
  L.g₃ = 140 * L.eisensteinSeries 6 :=
  g₃_eq_path

public noncomputable abbrev g₂Function (τ : ℍ) : ℂ := g₂Function_path τ

public noncomputable abbrev g₃Function (τ : ℍ) : ℂ := g₃Function_path τ

public noncomputable abbrev g₂Ext (z : ℂ) : ℂ := g₂Ext_path z

public noncomputable abbrev g₃Ext (z : ℂ) : ℂ := g₃Ext_path z

/--
[lattice_ofUpperHalfPlane_eq_addOne](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/EisensteinSeries.lean)
-/
public abbrev lattice_ofUpperHalfPlane_eq_addOne
  {τ : ℍ} :
-- imply
  (ofUpperHalfPlane τ).lattice = (ofUpperHalfPlane τ.addOne).lattice :=
  lattice_ofUpperHalfPlane_eq_addOne_path

/--
[isHomothetic_ofUpperHalfPlane_negInv](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/EisensteinSeries.lean)
-/
public abbrev isHomothetic_ofUpperHalfPlane_negInv
  {τ : ℍ} :
-- imply
  IsHomothetic (ofUpperHalfPlane τ) (ofUpperHalfPlane τ.negInv) :=
  isHomothetic_ofUpperHalfPlane_negInv_path

/--
[ComplexLattice.jInvariantLattice_eq_of_lattice_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/EisensteinSeries.lean)
-/
public abbrev ComplexLattice.jInvariantLattice_eq_of_lattice_eq
  {L L' : ComplexLattice}
-- given
  (h : L.lattice = L'.lattice) :
-- imply
  L.jInvariantLattice = L'.jInvariantLattice :=
  jInvariantLattice_eq_of_lattice_eq_path h

/--
[ComplexLattice.jInvariantLattice_eq_of_isHomothetic](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/EisensteinSeries.lean)
-/
public abbrev ComplexLattice.jInvariantLattice_eq_of_isHomothetic
  {L L' : ComplexLattice}
-- given
  (h : IsHomothetic L L') :
-- imply
  L'.jInvariantLattice = L.jInvariantLattice :=
  jInvariantLattice_eq_of_isHomothetic_path h

/--
[jFunction_add_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/EisensteinSeries.lean)
-/
public abbrev jFunction_add_one
  {τ : ℍ} :
-- imply
  jFunction τ.addOne = jFunction τ :=
  jFunction_add_one_path

/--
[jFunction_neg_inv](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/EisensteinSeries.lean)
-/
public abbrev jFunction_neg_inv
  {τ : ℍ} :
-- imply
  jFunction τ.negInv = jFunction τ :=
  jFunction_neg_inv_path

/--
Upstream states this as `sorry`: holomorphy of `τ ↦ ∑'_{m,n} (m + n τ)⁻⁴` on the upper half plane
requires local uniform convergence of the Eisenstein series, which is not yet formalized.
-/
public abbrev g₂Ext_differentiableOn :
  DifferentiableOn ℂ g₂Ext {z : ℂ | 0 < z.im} :=
  g₂Ext_differentiableOn_path

/--
Same as `g₂Ext_differentiableOn`, for weight 6; upstream states this as `sorry`.
-/
public abbrev g₃Ext_differentiableOn :
  DifferentiableOn ℂ g₃Ext {z : ℂ | 0 < z.im} :=
  g₃Ext_differentiableOn_path

/--
Nonvanishing of the discriminant of a lattice; upstream states this as `sorry`
(it amounts to the three half-period values of `℘` being pairwise distinct).
-/
public abbrev discriminantLattice_ne_zero' (L : ComplexLattice) :
  L.discriminantLattice ≠ 0 :=
  discriminantLattice_ne_zero'_path L

/--
[jFunction_ext_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/EisensteinSeries.lean)
-/
public abbrev jFunction_ext_eq
  {z : ℂ}
-- given
  (hz : 0 < z.im) :
-- imply
  (if h : 0 < z.im then jFunction ⟨z, h⟩ else 0) =
    1728 * g₂Ext z ^ 3 / (g₂Ext z ^ 3 - 27 * g₃Ext z ^ 2) :=
  jFunction_ext_eq_path hz

/--
[discriminant_ext_ne_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/EisensteinSeries.lean)
-/
public abbrev discriminant_ext_ne_zero
  {z : ℂ}
-- given
  (hz : 0 < z.im) :
-- imply
  g₂Ext z ^ 3 - 27 * g₃Ext z ^ 2 ≠ 0 :=
  discriminant_ext_ne_zero_path hz

/--
[jFunction_holomorphic](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/EisensteinSeries.lean)
-/
public abbrev jFunction_holomorphic :
-- imply
  DifferentiableOn ℂ (fun z : ℂ => if h : 0 < z.im then jFunction ⟨z, h⟩ else 0)
    {z : ℂ | 0 < z.im} :=
  jFunction_holomorphic_path


-- created on 2026-10-23
-- updated on 2026-12-18
