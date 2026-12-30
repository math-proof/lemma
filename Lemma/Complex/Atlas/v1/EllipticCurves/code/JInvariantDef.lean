module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.EllipticCurves.code.JInvariantDef
open JInvariant
variable [Field k]
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[shortWeierstrassCurve_c₄](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/JInvariantDef.lean)
-/
@[path]
private lemma main (A B : k) :
  (shortWeierstrassCurve A B).c₄ = -48 * A := by
  simp only [shortWeierstrassCurve, WeierstrassCurve.c₄, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄]
  ring


/--
[shortWeierstrassCurve_c₄](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/JInvariantDef.lean)
-/
public abbrev shortWeierstrassCurve_c₄ := @_root_.main


/--
[shortWeierstrassCurve_Δ](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/JInvariantDef.lean)
-/
@[path, simp]
private lemma shortWeierstrassCurve_Δ_path (A B : k) :
  (shortWeierstrassCurve A B).Δ = -16 * (4 * A ^ 3 + 27 * B ^ 2) := by
  simp only [shortWeierstrassCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring


/--
[shortWeierstrassCurve_Δ](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/JInvariantDef.lean)
-/
public abbrev shortWeierstrassCurve_Δ := @_root_.shortWeierstrassCurve_Δ_path


/--
[sixteen_ne_zero_of_two_ne_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/JInvariantDef.lean)
-/
@[path]
private lemma sixteen_ne_zero_of_two_ne_zero_path
-- given
  (h2 : (2 : k) ≠ 0) :
-- imply
  (16 : k) ≠ 0 := by
-- proof
  have : (16 : k) = 2 ^ 4 := by norm_num
  rw [this]; exact pow_ne_zero 4 h2


/--
[sixteen_ne_zero_of_two_ne_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/JInvariantDef.lean)
-/
public abbrev sixteen_ne_zero_of_two_ne_zero := @_root_.sixteen_ne_zero_of_two_ne_zero_path


/--
[shortWeierstrassCurve_isElliptic](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/JInvariantDef.lean)
-/
@[path]
private lemma shortWeierstrassCurve_isElliptic_path
  {A B : k}
-- given
  (h2 : (2 : k) ≠ 0)
  (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
-- imply
  (shortWeierstrassCurve A B).IsElliptic := by
-- proof
  constructor
  rw [isUnit_iff_ne_zero, shortWeierstrassCurve_Δ_path]
  exact mul_ne_zero (neg_ne_zero.mpr (sixteen_ne_zero_of_two_ne_zero_path h2)) hΔ


/--
[shortWeierstrassCurve_isElliptic](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/JInvariantDef.lean)
-/
public abbrev shortWeierstrassCurve_isElliptic := @_root_.shortWeierstrassCurve_isElliptic_path


/--
[j_eq_jInvariant](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/JInvariantDef.lean)
-/
@[path]
private lemma j_eq_jInvariant_path
  {A B : k}
-- given
  (h2 : (2 : k) ≠ 0)
  (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
-- imply
  letI : (shortWeierstrassCurve A B).IsElliptic :=
    shortWeierstrassCurve_isElliptic_path (A := A) (B := B) h2 hΔ
  (shortWeierstrassCurve A B).j = jInvariant A B := by
-- proof
  have : (shortWeierstrassCurve A B).IsElliptic :=
    shortWeierstrassCurve_isElliptic_path (A := A) (B := B) h2 hΔ
  rw [WeierstrassCurve.j_eq, jInvariant, shortWeierstrassCurve_Δ_path, main]
  have h16 : (16 : k) ≠ 0 := sixteen_ne_zero_of_two_ne_zero_path h2
  field_simp
  ring


/--
[j_eq_jInvariant](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/JInvariantDef.lean)
-/
public abbrev j_eq_jInvariant := @_root_.j_eq_jInvariant_path


/--
[jInvariant_of_A_eq_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/JInvariantDef.lean)
-/
@[path]
private lemma jInvariant_of_A_eq_zero_path
  {B : k} :
-- imply
  jInvariant (0 : k) B = 0 := by
-- proof
  simp [jInvariant]


/--
[jInvariant_of_A_eq_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/JInvariantDef.lean)
-/
public abbrev jInvariant_of_A_eq_zero := @_root_.jInvariant_of_A_eq_zero_path


/--
[jInvariant_of_B_eq_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/JInvariantDef.lean)
-/
@[path]
private lemma jInvariant_of_B_eq_zero_path
  {A : k}
-- given
  (hA : A ≠ 0)
  (h2 : (2 : k) ≠ 0) :
-- imply
  jInvariant A (0 : k) = 1728 := by
-- proof
  simp only [jInvariant, mul_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    add_zero]
  rw [mul_div_cancel_right₀]
  have h4 : (4 : k) ≠ 0 := by
    have : (4 : k) = 2 ^ 2 := by norm_num
    rw [this]; exact pow_ne_zero 2 h2
  exact mul_ne_zero h4 (pow_ne_zero 3 hA)


/--
[jInvariant_of_B_eq_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/JInvariantDef.lean)
-/
public abbrev jInvariant_of_B_eq_zero := @_root_.jInvariant_of_B_eq_zero_path


/--
[shortWeierstrassCurve_c](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/JInvariantDef.lean)
-/
@[path]
private lemma shortWeierstrassCurve_c_eq_path
  {A B : k} :
-- imply
  (shortWeierstrassCurve A B).c₄ = -48 * A := by
-- proof
  apply main


/--
[shortWeierstrassCurve_c](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/JInvariantDef.lean)
-/
public abbrev shortWeierstrassCurve_c_eq := @_root_.shortWeierstrassCurve_c_eq_path

/--
[shortWeierstrassCurve_](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/JInvariantDef.lean)
-/
@[path]
private lemma shortWeierstrassCurve_Delta_eq_path
  {A B : k} :
-- imply
  (shortWeierstrassCurve A B).Δ = -16 * (4 * A ^ 3 + 27 * B ^ 2) := by
-- proof
  apply shortWeierstrassCurve_Δ_path


-- created on 2026-10-23
-- updated on 2026-12-30