module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.AlgebraicGeometryI.code.CalabiYauHypersurface.Part2
open CYHyp SmoothProjectiveHypersurface
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[mkCurve'_elliptic](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CalabiYauHypersurface.lean)
-/
@[path]
private lemma main :
-- imply
  (mkCurve' 1).degK = 0 := by
-- proof
  norm_num [mkCurve']


/--
[mkCurve'_elliptic](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CalabiYauHypersurface.lean)
-/
public abbrev CYHyp.mkCurve'_elliptic := @_root_.main


/--
[adjunction_formula_hypersurface](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CalabiYauHypersurface.lean)
-/
@[path]
private lemma adjunction_formula_hypersurface_path
  {Y : SmoothProjectiveHypersurface} :
-- imply
  Y.canonicalTwist = (Y.d : ℤ) - (Y.n : ℤ) - 1 :=
-- proof
  rfl


/--
[adjunction_formula_hypersurface](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CalabiYauHypersurface.lean)
-/
public abbrev SmoothProjectiveHypersurface.adjunction_formula_hypersurface := @_root_.adjunction_formula_hypersurface_path


/--
[canonicalTwist_from_euler](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CalabiYauHypersurface.lean)
-/
@[path]
private lemma canonicalTwist_from_euler_path
  {Y : SmoothProjectiveHypersurface} :
-- imply
  Y.canonicalTwist = -((Y.n : ℤ) + 1) + (Y.d : ℤ) := by
-- proof
  simp only [canonicalTwist]; ring


/--
[canonicalTwist_from_euler](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CalabiYauHypersurface.lean)
-/
public abbrev SmoothProjectiveHypersurface.canonicalTwist_from_euler := @_root_.canonicalTwist_from_euler_path


/--
[adjunction_formula_from_euler_and_normal](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CalabiYauHypersurface.lean)
-/
@[path]
private lemma adjunction_formula_from_euler_and_normal_path
  {Y : SmoothProjectiveHypersurface} :
-- imply
  Y.canonicalTwist = (-(↑Y.n + 1) : ℤ) + (↑Y.d : ℤ) := by
-- proof
  simp only [canonicalTwist]; ring


/--
[adjunction_formula_from_euler_and_normal](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CalabiYauHypersurface.lean)
-/
public abbrev SmoothProjectiveHypersurface.adjunction_formula_from_euler_and_normal := @_root_.adjunction_formula_from_euler_and_normal_path


/--
[degCanonical_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CalabiYauHypersurface.lean)
-/
@[path]
private lemma degCanonical_eq_path
  {Y : SmoothProjectiveHypersurface} :
-- imply
  Y.degCanonical = (Y.d : ℤ) * ((Y.d : ℤ) - (Y.n : ℤ) - 1) :=
-- proof
  rfl



/--
[degCanonical_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CalabiYauHypersurface.lean)
-/
public abbrev SmoothProjectiveHypersurface.degCanonical_eq := @_root_.degCanonical_eq_path


/--
[degCanonical_expand](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CalabiYauHypersurface.lean)
-/
@[path]
private lemma degCanonical_expand_path
  {Y : SmoothProjectiveHypersurface} :
-- imply
  Y.degCanonical = (Y.d : ℤ) ^ 2 - (Y.d : ℤ) * ((Y.n : ℤ) + 1) := by
-- proof
  simp only [degCanonical, canonicalTwist]; ring


/--
[degCanonical_expand](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CalabiYauHypersurface.lean)
-/
public abbrev SmoothProjectiveHypersurface.degCanonical_expand := @_root_.degCanonical_expand_path


/--
[canonicalTwist_zero_iff_calabiYau](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CalabiYauHypersurface.lean)
-/
@[path]
private lemma canonicalTwist_zero_iff_calabiYau_path
  {Y : SmoothProjectiveHypersurface} :
-- imply
  Y.canonicalTwist = 0 ↔ Y.isCalabiYau := by
-- proof
  constructor
  · intro h; simp only [canonicalTwist, isCalabiYau] at *; omega
  · intro h; simp only [canonicalTwist, isCalabiYau] at *; omega


/--
[canonicalTwist_zero_iff_calabiYau](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CalabiYauHypersurface.lean)
-/
public abbrev SmoothProjectiveHypersurface.canonicalTwist_zero_iff_calabiYau := @_root_.canonicalTwist_zero_iff_calabiYau_path


/--
[degCanonical_zero_of_calabiYau](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CalabiYauHypersurface.lean)
-/
@[path]
private lemma degCanonical_zero_of_calabiYau_path
  {Y : SmoothProjectiveHypersurface}
-- given
  (h : Y.isCalabiYau) :
-- imply
  Y.degCanonical = 0 := by
-- proof
  simp only [degCanonical]
  rw [(canonicalTwist_zero_iff_calabiYau_path (Y := Y)).mpr h, mul_zero]


/--
[degCanonical_zero_of_calabiYau](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CalabiYauHypersurface.lean)
-/
public abbrev SmoothProjectiveHypersurface.degCanonical_zero_of_calabiYau := @_root_.degCanonical_zero_of_calabiYau_path


/--
[calabiYau_of_degCanonical_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CalabiYauHypersurface.lean)
-/
@[path]
private lemma calabiYau_of_degCanonical_zero_path
  {Y : SmoothProjectiveHypersurface}
-- given
  (h : Y.degCanonical = 0) :
-- imply
  Y.isCalabiYau := by
-- proof
  simp only [degCanonical, canonicalTwist] at h
  have hd_pos : (Y.d : ℤ) ≠ 0 := by have := Y.hd; omega
  rcases mul_eq_zero.mp h with h1 | h1
  · exact absurd h1 hd_pos
  · simp only [isCalabiYau]
    have : (Y.d : ℤ) - (Y.n : ℤ) - 1 = 0 := h1
    omega


/--
[calabiYau_of_degCanonical_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CalabiYauHypersurface.lean)
-/
public abbrev SmoothProjectiveHypersurface.calabiYau_of_degCanonical_zero := @_root_.calabiYau_of_degCanonical_zero_path


/--
[ellipticCurve_isCalabiYau](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CalabiYauHypersurface.lean)
-/
@[path]
private lemma ellipticCurve_isCalabiYau_path :
-- imply
  ellipticCurve.isCalabiYau := by
-- proof
  unfold isCalabiYau ellipticCurve; rfl


/--
[ellipticCurve_isCalabiYau](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CalabiYauHypersurface.lean)
-/
public abbrev SmoothProjectiveHypersurface.ellipticCurve_isCalabiYau := @_root_.ellipticCurve_isCalabiYau_path


/--
[K3surface_isCalabiYau](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CalabiYauHypersurface.lean)
-/
@[path]
private lemma K3surface_isCalabiYau_path :
-- imply
  K3surface.isCalabiYau := by
-- proof
  unfold isCalabiYau K3surface; rfl


/--
[K3surface_isCalabiYau](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CalabiYauHypersurface.lean)
-/
public abbrev SmoothProjectiveHypersurface.K3surface_isCalabiYau := @_root_.K3surface_isCalabiYau_path


/--
[CY3fold_isCalabiYau](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CalabiYauHypersurface.lean)
-/
@[path]
private lemma CY3fold_isCalabiYau_path :
-- imply
  CY3fold.isCalabiYau := by
-- proof
  unfold isCalabiYau CY3fold; rfl


/--
[CY3fold_isCalabiYau](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CalabiYauHypersurface.lean)
-/
public abbrev SmoothProjectiveHypersurface.CY3fold_isCalabiYau := @_root_.CY3fold_isCalabiYau_path


/--
[ellipticCurve_canonicalTwist](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CalabiYauHypersurface.lean)
-/
@[path]
private lemma ellipticCurve_canonicalTwist_path :
-- imply
  ellipticCurve.canonicalTwist = 0 := by
-- proof
  simp [canonicalTwist, ellipticCurve]


/--
[ellipticCurve_canonicalTwist](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CalabiYauHypersurface.lean)
-/
public abbrev SmoothProjectiveHypersurface.ellipticCurve_canonicalTwist := @_root_.ellipticCurve_canonicalTwist_path


/--
[ellipticCurve_degCanonical_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CalabiYauHypersurface.lean)
-/
@[path]
private lemma ellipticCurve_degCanonical_zero_path :
-- imply
  ellipticCurve.degCanonical = 0 :=
-- proof
  degCanonical_zero_of_calabiYau_path (Y := _) ellipticCurve_isCalabiYau_path


/--
[ellipticCurve_degCanonical_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CalabiYauHypersurface.lean)
-/
public abbrev SmoothProjectiveHypersurface.ellipticCurve_degCanonical_zero := @_root_.ellipticCurve_degCanonical_zero_path


/--
[K3surface_degCanonical_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CalabiYauHypersurface.lean)
-/
@[path]
private lemma K3surface_degCanonical_zero_path :
-- imply
  K3surface.degCanonical = 0 :=
-- proof
  degCanonical_zero_of_calabiYau_path (Y := _) K3surface_isCalabiYau_path


/--
[K3surface_degCanonical_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CalabiYauHypersurface.lean)
-/
public abbrev SmoothProjectiveHypersurface.K3surface_degCanonical_zero := @_root_.K3surface_degCanonical_zero_path


/--
[calabiYau_general](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CalabiYauHypersurface.lean)
-/
@[path]
private lemma calabiYau_general_path
  {n : ℕ}
-- given
  (hn : 1 ≤ n) :
-- imply
  (let Y : SmoothProjectiveHypersurface := { n := n, d := n + 1, hn := hn, hd := by omega }
   Y.canonicalTwist = 0) := by
  simp [canonicalTwist]


/--
[calabiYau_general](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CalabiYauHypersurface.lean)
-/
public abbrev SmoothProjectiveHypersurface.calabiYau_general := @_root_.calabiYau_general_path


/--
[degCanonical_plane_curve](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CalabiYauHypersurface.lean)
-/
@[path]
private lemma degCanonical_plane_curve_path
  {d : ℕ}
-- given
  (hd : 1 ≤ d) :
-- imply
  (let Y : SmoothProjectiveHypersurface := { n := 2, d := d, hn := by omega, hd := hd }
   Y.degCanonical = (d : ℤ) * ((d : ℤ) - 3)) := by
  simp only [degCanonical, canonicalTwist]
  ring


/--
[degCanonical_plane_curve](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CalabiYauHypersurface.lean)
-/
public abbrev SmoothProjectiveHypersurface.degCanonical_plane_curve := @_root_.degCanonical_plane_curve_path


/--
[genus_from_adjunction](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CalabiYauHypersurface.lean)
-/
@[path]
private lemma genus_from_adjunction_path
  {d : ℕ}
  {g : ℤ}
-- given
  (hd : 1 ≤ d)
  (hg : 2 * g - 2 = (SmoothProjectiveHypersurface.mk 2 d (by omega) hd).degCanonical) :
-- imply
  2 * g = ((d : ℤ) - 1) * ((d : ℤ) - 2) := by
-- proof
  simp only [degCanonical, canonicalTwist] at hg
  push_cast at hg ⊢
  nlinarith


/--
[genus_from_adjunction](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CalabiYauHypersurface.lean)
-/
public abbrev SmoothProjectiveHypersurface.genus_from_adjunction := @_root_.genus_from_adjunction_path


/--
[degCanonical_line](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CalabiYauHypersurface.lean)
-/
@[path]
private lemma degCanonical_line_path :
-- imply
  (mk 2 1 (by omega) (by omega)).degCanonical = -2 := by
-- proof
  simp [degCanonical, canonicalTwist]


/--
[degCanonical_line](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CalabiYauHypersurface.lean)
-/
public abbrev SmoothProjectiveHypersurface.degCanonical_line := @_root_.degCanonical_line_path


/--
[degCanonical_conic](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CalabiYauHypersurface.lean)
-/
@[path]
private lemma degCanonical_conic_path :
-- imply
  (mk 2 2 (by omega) (by omega)).degCanonical = -2 := by
-- proof
  simp [degCanonical, canonicalTwist]


/--
[degCanonical_conic](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CalabiYauHypersurface.lean)
-/
public abbrev SmoothProjectiveHypersurface.degCanonical_conic := @_root_.degCanonical_conic_path


/--
[degCanonical_cubic](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CalabiYauHypersurface.lean)
-/
@[path]
private lemma degCanonical_cubic_path :
-- imply
  (mk 2 3 (by omega) (by omega)).degCanonical = 0 := by
-- proof
  simp [degCanonical, canonicalTwist]


/--
[degCanonical_cubic](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CalabiYauHypersurface.lean)
-/
public abbrev SmoothProjectiveHypersurface.degCanonical_cubic := @_root_.degCanonical_cubic_path


/--
[degCanonical_quartic](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CalabiYauHypersurface.lean)
-/
@[path]
private lemma degCanonical_quartic_path :
-- imply
  (mk 2 4 (by omega) (by omega)).degCanonical = 4 := by
-- proof
  simp [degCanonical, canonicalTwist]


/--
[degCanonical_quartic](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CalabiYauHypersurface.lean)
-/
public abbrev SmoothProjectiveHypersurface.degCanonical_quartic := @_root_.degCanonical_quartic_path


/--
[elliptic_degK_consistent](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CalabiYauHypersurface.lean)
-/
@[path]
private lemma elliptic_degK_consistent_path :
-- imply
  ellipticCurve.degCanonical = 0 ∧ (mkCurve' 1).degK = 0 :=
-- proof
  ⟨ellipticCurve_degCanonical_zero_path, main⟩


/--
[elliptic_degK_consistent](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CalabiYauHypersurface.lean)
-/
public abbrev SmoothProjectiveHypersurface.elliptic_degK_consistent := @_root_.elliptic_degK_consistent_path


/--
[degK_hypersurface_formula](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CalabiYauHypersurface.lean)
-/
@[path]
private lemma degK_hypersurface_formula_path
  {n d : ℤ} :
-- imply
  degK_hypersurface n d = d * (d - (n + 1)) :=
-- proof
  rfl



/--
[degK_hypersurface_formula](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CalabiYauHypersurface.lean)
-/
public abbrev SmoothProjectiveHypersurface.degK_hypersurface_formula := @_root_.degK_hypersurface_formula_path


/--
[degCanonical_eq_degK_hypersurface](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CalabiYauHypersurface.lean)
-/
@[path]
private lemma degCanonical_eq_degK_hypersurface_path
  {Y : SmoothProjectiveHypersurface} :
-- imply
  Y.degCanonical = degK_hypersurface (Y.n : ℤ) (Y.d : ℤ) := by
-- proof
  simp only [degCanonical, degK_hypersurface, canonicalTwist]; ring


/--
[degCanonical_eq_degK_hypersurface](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CalabiYauHypersurface.lean)
-/
public abbrev SmoothProjectiveHypersurface.degCanonical_eq_degK_hypersurface := @_root_.degCanonical_eq_degK_hypersurface_path


/--
[mkCurve'_degK](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CalabiYauHypersurface.lean)
-/
@[path]
private lemma mkCurve'_degK_eq_path
  {g : ℕ} :
-- imply
  (mkCurve' g).degK = 2 * (g : ℤ) - 2 := by
-- proof
  rfl


-- created on 2026-10-23
-- updated on 2026-12-30