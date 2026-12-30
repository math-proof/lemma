module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
open Complex Filter Topology Nat
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[riemannZeta_eq_tsum_one_div_nat_cpow](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/RiemannZeta.lean)
-/
@[path]
private lemma main
  {s : ℂ}
-- given
  (hs : 1 < s.re) :
-- imply
  riemannZeta s = ∑' n : ℕ, 1 / (↑n : ℂ) ^ s :=
-- proof
  zeta_eq_tsum_one_div_nat_cpow hs


/--
[riemannZeta_eq_tsum_one_div_nat_cpow](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/RiemannZeta.lean)
-/
public abbrev RiemannZetaFunction.riemannZeta_eq_tsum_one_div_nat_cpow := @_root_.main



/--
[riemannZeta_eulerProduct_hasProd](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/RiemannZeta.lean)
-/
@[path]
private lemma riemannZeta_eulerProduct_hasProd_path
  {s : ℂ}
-- given
  (hs : 1 < s.re) :
-- imply
  HasProd (fun p : Nat.Primes ↦ (1 - (↑(↑p) : ℂ) ^ (-s))⁻¹) (riemannZeta s) :=
-- proof
  _root_.riemannZeta_eulerProduct_hasProd hs


/--
[riemannZeta_eulerProduct_hasProd](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/RiemannZeta.lean)
-/
public abbrev RiemannZetaFunction.riemannZeta_eulerProduct_hasProd := @_root_.riemannZeta_eulerProduct_hasProd_path



/--
[riemannZeta_ne_zero_of_one_lt_re](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/RiemannZeta.lean)
-/
@[path]
private lemma riemannZeta_ne_zero_of_one_lt_re_path
  {s : ℂ}
-- given
  (hs : 1 < s.re) :
-- imply
  riemannZeta s ≠ 0 :=
-- proof
  _root_.riemannZeta_ne_zero_of_one_lt_re hs


/--
[riemannZeta_ne_zero_of_one_lt_re](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/RiemannZeta.lean)
-/
public abbrev RiemannZetaFunction.riemannZeta_ne_zero_of_one_lt_re := @_root_.riemannZeta_ne_zero_of_one_lt_re_path



/--
[riemannZeta_eulerProduct_and_nonvanishing](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/RiemannZeta.lean)
-/
@[path]
private lemma riemannZeta_eulerProduct_and_nonvanishing_path
  {s : ℂ}
-- given
  (hs : 1 < s.re) :
-- imply
  HasProd (fun p : Nat.Primes ↦ (1 - (↑(↑p) : ℂ) ^ (-s))⁻¹) (riemannZeta s) ∧ riemannZeta s ≠ 0 :=
-- proof
  ⟨riemannZeta_eulerProduct_hasProd_path hs, riemannZeta_ne_zero_of_one_lt_re_path hs⟩


/--
[riemannZeta_eulerProduct_and_nonvanishing](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/RiemannZeta.lean)
-/
public abbrev RiemannZetaFunction.riemannZeta_eulerProduct_and_nonvanishing := @_root_.riemannZeta_eulerProduct_and_nonvanishing_path



/--
[riemannZeta_differentiableAt](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/RiemannZeta.lean)
-/
@[path]
private lemma riemannZeta_differentiableAt_path
  {s : ℂ}
-- given
  (hs : s ≠ 1) :
-- imply
  DifferentiableAt ℂ riemannZeta s :=
-- proof
  differentiableAt_riemannZeta hs


/--
[riemannZeta_differentiableAt](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/RiemannZeta.lean)
-/
public abbrev RiemannZetaFunction.riemannZeta_differentiableAt := @_root_.riemannZeta_differentiableAt_path



/--
[riemannZeta_residue_eq_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/RiemannZeta.lean)
-/
@[path]
private lemma riemannZeta_residue_eq_one_path :
-- imply
  Tendsto (fun s ↦ (s - 1) * riemannZeta s) (𝓝[≠] 1) (𝓝 1) :=
-- proof
  riemannZeta_residue_one


/--
[riemannZeta_residue_eq_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/RiemannZeta.lean)
-/
public abbrev RiemannZetaFunction.riemannZeta_residue_eq_one := @_root_.riemannZeta_residue_eq_one_path



/--
[riemannZeta_meromorphic_with_residue](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/RiemannZeta.lean)
-/
@[path]
private lemma riemannZeta_meromorphic_with_residue_path :
-- imply
  (∀ s : ℂ, s ≠ 1 → DifferentiableAt ℂ riemannZeta s) ∧ Tendsto (fun s ↦ (s - 1) * riemannZeta s) (𝓝[≠] 1) (𝓝 1) :=
-- proof
  ⟨fun _ hs ↦ riemannZeta_differentiableAt_path hs, riemannZeta_residue_eq_one_path⟩


/--
[riemannZeta_meromorphic_with_residue](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/RiemannZeta.lean)
-/
public abbrev RiemannZetaFunction.riemannZeta_meromorphic_with_residue := @_root_.riemannZeta_meromorphic_with_residue_path



/--
[mertens_norm_zeta_product_ge_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/RiemannZeta.lean)
-/
@[path]
private lemma mertens_norm_zeta_product_ge_one_path
  {x y : ℝ}
-- given
  (hx : 1 < x) :
-- imply
  ‖riemannZeta (↑x) ^ 3 * riemannZeta (↑x + ↑y * Complex.I) ^ 4 * riemannZeta (↑x + 2 * ↑y * Complex.I)‖ ≥ 1 := by
-- proof
  have hx'_pos : (0 : ℝ) < x - 1 := by linarith
  have hmathlib := DirichletCharacter.norm_LFunction_product_ge_one
    (1 : DirichletCharacter ℂ 1) hx'_pos y
  simp only [DirichletCharacter.LFunction_modOne_eq] at hmathlib
  have harg : (1 : ℂ) + (↑(x - 1) : ℂ) = ↑x := by
    simp only [Complex.ofReal_sub, Complex.ofReal_one]; ring
  rw [harg] at hmathlib
  convert hmathlib using 3 <;> ring_nf


/--
[mertens_norm_zeta_product_ge_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/RiemannZeta.lean)
-/
public abbrev RiemannZetaFunction.mertens_norm_zeta_product_ge_one := @_root_.mertens_norm_zeta_product_ge_one_path



/--
[riemannZeta_ne_zero_of_one_le_re](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/RiemannZeta.lean)
-/
@[path]
private lemma riemannZeta_ne_zero_of_one_le_re_path
  {s : ℂ}
-- given
  (hs : 1 ≤ s.re) :
-- imply
  riemannZeta s ≠ 0 :=
-- proof
  _root_.riemannZeta_ne_zero_of_one_le_re hs


-- created on 2026-10-23
-- updated on 2026-12-30