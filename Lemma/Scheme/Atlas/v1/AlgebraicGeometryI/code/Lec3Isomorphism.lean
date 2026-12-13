module
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.AlgebraicGeometryI.code.Lec3Isomorphism
open CategoryTheory AlgebraicGeometry


public abbrev AlgebraicGeometry.isIsomorphism_iff_isIso
  {X Y : Scheme}
  {f : X ⟶ Y} :
-- imply
  IsIsomorphism f ↔ IsIso f := by
-- proof
  constructor
  ·
    rintro ⟨g, hfg, hgf⟩
    exact ⟨⟨g, hfg, hgf⟩⟩
  ·
    intro h
    exact ⟨inv f, IsIso.hom_inv_id f, IsIso.inv_hom_id f⟩

/--
[isIsomorphism_iff_isIso](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec3Isomorphism.lean)
-/
@[path]
private lemma main
  {X Y : Scheme}
  {f : X ⟶ Y} :
-- imply
  IsIsomorphism f ↔ IsIso f :=
-- proof
  AlgebraicGeometry.isIsomorphism_iff_isIso

public abbrev AlgebraicGeometry.IsIsomorphism.inverse_unique
  {X Y : Scheme}
  {f : X ⟶ Y}
  {g₁ g₂ : Y ⟶ X}
-- given
  (_ : IsIsomorphism f)
  (hg₁ : f ≫ g₁ = 𝟙 X ∧ g₁ ≫ f = 𝟙 Y)
  (hg₂ : f ≫ g₂ = 𝟙 X ∧ g₂ ≫ f = 𝟙 Y) :
-- imply
  g₁ = g₂ := by
-- proof
  calc
    _ = 𝟙 Y ≫ g₁ := by simp
    _ = (g₂ ≫ f) ≫ g₁ := by rw [hg₂.2]
    _ = g₂ ≫ (f ≫ g₁) := by rw [Category.assoc]
    _ = g₂ ≫ 𝟙 X := by rw [hg₁.1]
    _ = g₂ := by simp

/--
[IsIsomorphism.inverse_unique](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec3Isomorphism.lean)
-/
@[path]
private lemma inverse_unique
  {X Y : Scheme}
  {f : X ⟶ Y}
  {g₁ g₂ : Y ⟶ X}
-- given
  (hf : IsIsomorphism f)
  (hg₁ : f ≫ g₁ = 𝟙 X ∧ g₁ ≫ f = 𝟙 Y)
  (hg₂ : f ≫ g₂ = 𝟙 X ∧ g₂ ≫ f = 𝟙 Y) :
-- imply
  g₁ = g₂ :=
-- proof
  AlgebraicGeometry.IsIsomorphism.inverse_unique hf hg₁ hg₂

public abbrev AlgebraicGeometry.isIsomorphism_id
  {X : Scheme} :
-- imply
  IsIsomorphism (𝟙 X) :=
-- proof
  ⟨𝟙 X, Category.comp_id _, Category.comp_id _⟩

/--
[isIsomorphism_id](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec3Isomorphism.lean)
-/
@[path]
private lemma isIsomorphism_id
  {X : Scheme} :
-- imply
  IsIsomorphism (𝟙 X) :=
-- proof
  AlgebraicGeometry.isIsomorphism_id

public abbrev AlgebraicGeometry.IsIsomorphism.comp
  {X Y Z : Scheme}
  {f : X ⟶ Y}
  {g : Y ⟶ Z}
-- given
  (hf : IsIsomorphism f)
  (hg : IsIsomorphism g) :
-- imply
  IsIsomorphism (f ≫ g) := by
-- proof
  obtain ⟨f', hff', hf'f⟩ := hf
  obtain ⟨g', hgg', hg'g⟩ := hg
  refine ⟨g' ≫ f', ?_, ?_⟩
  ·
    calc
      _ = f ≫ (g ≫ g') ≫ f' := by simp [Category.assoc]
      _ = f ≫ 𝟙 Y ≫ f' := by rw [hgg']
      _ = f ≫ f' := by simp
      _ = 𝟙 X := hff'
  ·
    calc
      _ = g' ≫ (f' ≫ f) ≫ g := by simp [Category.assoc]
      _ = g' ≫ 𝟙 Y ≫ g := by rw [hf'f]
      _ = g' ≫ g := by simp
      _ = 𝟙 Z := hg'g

/--
[IsIsomorphism.comp](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec3Isomorphism.lean)
-/
@[path]
private lemma comp
  {X Y Z : Scheme}
  {f : X ⟶ Y}
  {g : Y ⟶ Z}
-- given
  (hf : IsIsomorphism f)
  (hg : IsIsomorphism g) :
-- imply
  IsIsomorphism (f ≫ g) :=
-- proof
  AlgebraicGeometry.IsIsomorphism.comp hf hg

public abbrev AlgebraicGeometry.IsIsomorphism.inverse
  {X Y : Scheme}
  {f : X ⟶ Y}
-- given
  (hf : IsIsomorphism f) :
-- imply
  ∃ g : Y ⟶ X, IsIsomorphism g := by
-- proof
  obtain ⟨g, hfg, hgf⟩ := hf
  exact ⟨g, f, hgf, hfg⟩

/--
[IsIsomorphism.inverse](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec3Isomorphism.lean)
-/
@[path]
private lemma inverse
  {X Y : Scheme}
  {f : X ⟶ Y}
-- given
  (hf : IsIsomorphism f) :
-- imply
  ∃ g : Y ⟶ X, IsIsomorphism g :=
-- proof
  AlgebraicGeometry.IsIsomorphism.inverse hf


-- created on 2026-10-23
-- updated on 2026-12-13
