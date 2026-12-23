module
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.ArithmeticGeometry.code.GenusZeroP1
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open AlgebraicGeometry CategoryTheory Polynomial


/--
[projectiveLineAsCurve_genus_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/GenusZeroP1.lean)
-/
@[path]
private lemma main
  [Field k] :
-- imply
  (projectiveLineAsCurve k).genus = 0 := by
-- proof
  unfold SmoothProjectiveCurveOverField.genus
  split_ifs with h
  ·
    exfalso
    change IsIso (Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k))) at h
    rw [AlgebraicGeometry.isIso_SpecMap_iff] at h
    obtain ⟨a, ha⟩ := h.2 Polynomial.X
    have hc := congrArg (fun p : Polynomial k => p.coeff 1) ha
    simp at hc
  · rfl

/--
[projectiveLineAsCurve_hasRationalPoint](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/GenusZeroP1.lean)
-/
@[path]
private lemma projectiveLineAsCurve_hasRationalPoint_path
  [Field k] :
-- imply
  (projectiveLineAsCurve k).HasRationalPoint := by
-- proof
  refine ⟨Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (RingHom.id k) (0 : k))), ?_⟩
  show Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (RingHom.id k) (0 : k))) ≫
    Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k)) = 𝟙 _
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1
  rw [← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_id]
  congr 1
  ext x
  simp

/--
[SmoothProjectiveCurveOverField.genus_eq_of_k_iso](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/GenusZeroP1.lean)
-/
@[path]
private lemma genus_eq_of_k_iso_path
  [Field k]
  {C₁ C₂ : SmoothProjectiveCurveOverField k}
  {φ : C₁.toScheme ≅ C₂.toScheme}
-- given
  (h : φ.hom ≫ C₂.structureMorphism = C₁.structureMorphism) :
-- imply
  C₁.genus = C₂.genus := by
-- proof
  unfold SmoothProjectiveCurveOverField.genus
  have hiff : IsIso C₁.structureMorphism ↔ IsIso C₂.structureMorphism := by
    constructor
    ·
      intro h₁
      have h₂ : C₂.structureMorphism = φ.inv ≫ C₁.structureMorphism := by
        rw [← h]
        simp [Iso.inv_hom_id_assoc]
      rw [h₂]
      infer_instance
    ·
      intro h₂
      have h₁ : C₁.structureMorphism = φ.hom ≫ C₂.structureMorphism := h.symm
      rw [h₁]
      infer_instance
  if h : IsIso C₁.structureMorphism then
    simp [h, hiff.mp h]
  else
    simp [h, mt hiff.mpr h]

/--
[SmoothProjectiveCurveOverField.hasRationalPoint_of_k_iso](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/GenusZeroP1.lean)
-/
@[path]
private lemma hasRationalPoint_of_k_iso_path
  [Field k]
  {C₁ C₂ : SmoothProjectiveCurveOverField k}
  {φ : C₁.toScheme ≅ C₂.toScheme}
-- given
  (h₀ : φ.hom ≫ C₂.structureMorphism = C₁.structureMorphism)
  (h₁ : C₂.HasRationalPoint) :
-- imply
  C₁.HasRationalPoint := by
-- proof
  obtain ⟨s, hs⟩ := h₁
  refine ⟨s ≫ φ.inv, ?_⟩
  rw [← h₀]
  simp [Iso.inv_hom_id_assoc, hs]

/--
[SmoothProjectiveCurveOverField.genus_zero_of_isIsomorphicToP1](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/GenusZeroP1.lean)
-/
@[path]
private lemma genus_zero_of_isIsomorphicToP1_path
  [Field k]
  {C : SmoothProjectiveCurveOverField k}
-- given
  (h : C.IsIsomorphicToP1) :
-- imply
  C.genus = 0 := by
-- proof
  obtain ⟨φ, hφ⟩ := h
  rw [genus_eq_of_k_iso_path (C₁ := C) (C₂ := projectiveLineAsCurve k) hφ, main]

/--
[SmoothProjectiveCurveOverField.hasRationalPoint_of_isIsomorphicToP1](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/GenusZeroP1.lean)
-/
@[path]
private lemma hasRationalPoint_of_isIsomorphicToP1_path
  [Field k]
  {C : SmoothProjectiveCurveOverField k}
-- given
  (h : C.IsIsomorphicToP1) :
-- imply
  C.HasRationalPoint := by
-- proof
  obtain ⟨φ, hφ⟩ := h
  exact hasRationalPoint_of_k_iso_path (C₁ := C) (C₂ := projectiveLineAsCurve k) hφ
    (projectiveLineAsCurve_hasRationalPoint_path (k := k))

/--
[projectiveLineAsCurve_genus_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/GenusZeroP1.lean)
-/
public abbrev projectiveLineAsCurve_genus_zero
  {k : Type*}
  [Field k] :
  (projectiveLineAsCurve k).genus = 0 :=
  main (k := k)

/--
[projectiveLineAsCurve_hasRationalPoint](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/GenusZeroP1.lean)
-/
public abbrev projectiveLineAsCurve_hasRationalPoint
  {k : Type*}
  [Field k] :
  (projectiveLineAsCurve k).HasRationalPoint :=
  projectiveLineAsCurve_hasRationalPoint_path (k := k)

/--
[SmoothProjectiveCurveOverField.genus_eq_of_k_iso](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/GenusZeroP1.lean)
-/
public abbrev SmoothProjectiveCurveOverField.genus_eq_of_k_iso
  [Field k]
  {C₁ C₂ : SmoothProjectiveCurveOverField k}
  {φ : C₁.toScheme ≅ C₂.toScheme}
-- given
  (hφ : φ.hom ≫ C₂.structureMorphism = C₁.structureMorphism) :
-- imply
  C₁.genus = C₂.genus :=
  genus_eq_of_k_iso_path (C₁ := C₁) (C₂ := C₂) (φ := φ) hφ

/--
[SmoothProjectiveCurveOverField.hasRationalPoint_of_k_iso](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/GenusZeroP1.lean)
-/
public abbrev SmoothProjectiveCurveOverField.hasRationalPoint_of_k_iso
  [Field k]
  {C₁ C₂ : SmoothProjectiveCurveOverField k}
  {φ : C₁.toScheme ≅ C₂.toScheme}
-- given
  (hφ : φ.hom ≫ C₂.structureMorphism = C₁.structureMorphism)
  (hpt : C₂.HasRationalPoint) :
-- imply
  C₁.HasRationalPoint :=
  hasRationalPoint_of_k_iso_path (C₁ := C₁) (C₂ := C₂) (φ := φ) hφ hpt

/--
[SmoothProjectiveCurveOverField.genus_zero_of_isIsomorphicToP1](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/GenusZeroP1.lean)
-/
public abbrev SmoothProjectiveCurveOverField.genus_zero_of_isIsomorphicToP1
  [Field k]
  {C : SmoothProjectiveCurveOverField k}
-- given
  (hiso : C.IsIsomorphicToP1) :
-- imply
  C.genus = 0 :=
  genus_zero_of_isIsomorphicToP1_path (C := C) hiso

/--
[SmoothProjectiveCurveOverField.hasRationalPoint_of_isIsomorphicToP1](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/GenusZeroP1.lean)
-/
public abbrev SmoothProjectiveCurveOverField.hasRationalPoint_of_isIsomorphicToP1
  [Field k]
  {C : SmoothProjectiveCurveOverField k}
-- given
  (hiso : C.IsIsomorphicToP1) :
-- imply
  C.HasRationalPoint :=
  hasRationalPoint_of_isIsomorphicToP1_path (C := C) hiso

/- Theorem 23.1 (forward direction): a smooth projective curve of genus zero with a rational
point is $k$-isomorphic to $\mathbb{P}^1_k$. -/

-- created on 2026-10-23
-- updated on 2026-12-23
