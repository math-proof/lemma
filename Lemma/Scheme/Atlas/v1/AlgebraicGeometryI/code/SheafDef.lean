module
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.AlgebraicGeometryI.code.SheafDef
open TopCat TopCat.Presheaf CategoryTheory CategoryTheory.Limits TopologicalSpace TopologicalSpace.Opens Opposite


public abbrev _root_.TopCat.Presheaf.isSheafUniqueGluing_iff_gluing_and_locality
  [Category C]
  {D : C → C → Type*} {E : C → Type*} [∀ X Y, FunLike (D X Y) (E X) (E Y)] [ConcreteCategory C D]
  {X : TopCat.{x}}
  {F : Presheaf C X} :
-- imply
  F.IsSheafUniqueGluing ↔ F.SatisfiesGluing ∧ F.SatisfiesLocality := by
-- proof
  constructor
  ·
    intro h
    refine ⟨fun ι U sf hcompat => ?_, fun ι U s t heq => ?_⟩
    ·
      obtain ⟨s, hs, _⟩ := h U sf hcompat
      exact ⟨s, hs⟩
    ·
      let sf := fun i => F.map (Opens.leSupr U i).op s
      have hcompat_sf : F.IsCompatible U sf := by
        intro i j
        simp only [sf, ← ConcreteCategory.comp_apply, ← F.map_comp]
        rfl
      obtain ⟨gl, _, huniq⟩ := h U sf hcompat_sf
      exact (huniq s (fun _ => rfl)).trans (huniq t (fun i => (heq i).symm)).symm
  ·
    intro ⟨hglue, hloc⟩ ι U sf hcompat
    obtain ⟨s, hs⟩ := hglue U sf hcompat
    exact ⟨s, hs, fun t ht => hloc U t s (fun i => by rw [ht i, hs i])⟩

public abbrev _root_.TopCat.Presheaf.isSheaf_iff_gluing_and_locality
  [Category C]
  [HasLimitsOfSize.{x, x} C]
  {D : C → C → Type*} {E : C → Type*} [∀ X Y, FunLike (D X Y) (E X) (E Y)] [ConcreteCategory C D] [(forget C).ReflectsIsomorphisms] [PreservesLimitsOfSize.{x, x} (forget C)]
  {X : TopCat.{x}}
  {F : Presheaf C X} :
-- imply
  F.IsSheaf ↔ F.SatisfiesGluing ∧ F.SatisfiesLocality := by
-- proof
  rw [isSheaf_iff_isSheafUniqueGluing F, isSheafUniqueGluing_iff_gluing_and_locality]

public abbrev _root_.TopCat.Sheaf.satisfiesGluing
  [Category C]
  [HasLimitsOfSize.{x, x} C]
  {D : C → C → Type*} {E : C → Type*} [∀ X Y, FunLike (D X Y) (E X) (E Y)] [ConcreteCategory C D] [(forget C).ReflectsIsomorphisms] [PreservesLimitsOfSize.{x, x} (forget C)]
  {X : TopCat.{x}}
  {ℱ : TopCat.Sheaf C X} :
-- imply
  SatisfiesGluing ℱ.1 :=
-- proof
  ((isSheaf_iff_gluing_and_locality (F := ℱ.1)).mp ℱ.2).1

public abbrev _root_.TopCat.Sheaf.satisfiesLocality
  [Category C]
  [HasLimitsOfSize.{x, x} C]
  {D : C → C → Type*} {E : C → Type*} [∀ X Y, FunLike (D X Y) (E X) (E Y)] [ConcreteCategory C D] [(forget C).ReflectsIsomorphisms] [PreservesLimitsOfSize.{x, x} (forget C)]
  {X : TopCat.{x}}
  {ℱ : TopCat.Sheaf C X} :
-- imply
  SatisfiesLocality ℱ.1 :=
-- proof
  ((isSheaf_iff_gluing_and_locality (F := ℱ.1)).mp ℱ.2).2


/--
[isSheafUniqueGluing_iff_gluing_and_locality](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SheafDef.lean)
-/
@[path]
private lemma main
  [Category C]
  {D : C → C → Type*} {E : C → Type*} [∀ X Y, FunLike (D X Y) (E X) (E Y)] [ConcreteCategory C D]
  {X : TopCat.{x}}
  {F : Presheaf C X} :
-- imply
  F.IsSheafUniqueGluing ↔ F.SatisfiesGluing ∧ F.SatisfiesLocality :=
-- proof
  TopCat.Presheaf.isSheafUniqueGluing_iff_gluing_and_locality

/--
[isSheaf_iff_gluing_and_locality](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SheafDef.lean)
-/
@[path]
private lemma isSheaf_iff_gluing_and_locality
  [Category C]
  [HasLimitsOfSize.{x, x} C]
  {D : C → C → Type*} {E : C → Type*} [∀ X Y, FunLike (D X Y) (E X) (E Y)] [ConcreteCategory C D] [(forget C).ReflectsIsomorphisms] [PreservesLimitsOfSize.{x, x} (forget C)]
  {X : TopCat.{x}}
  {F : Presheaf C X} :
-- imply
  F.IsSheaf ↔ F.SatisfiesGluing ∧ F.SatisfiesLocality :=
-- proof
  TopCat.Presheaf.isSheaf_iff_gluing_and_locality

/--
[_root_.TopCat.Sheaf.satisfiesGluing](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SheafDef.lean)
-/
@[path]
private lemma satisfiesGluing
  [Category C]
  [HasLimitsOfSize.{x, x} C]
  {D : C → C → Type*} {E : C → Type*} [∀ X Y, FunLike (D X Y) (E X) (E Y)] [ConcreteCategory C D] [(forget C).ReflectsIsomorphisms] [PreservesLimitsOfSize.{x, x} (forget C)]
  {X : TopCat.{x}}
  {ℱ : TopCat.Sheaf C X} :
-- imply
  SatisfiesGluing ℱ.1 :=
-- proof
  _root_.TopCat.Sheaf.satisfiesGluing

/--
[_root_.TopCat.Sheaf.satisfiesLocality](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SheafDef.lean)
-/
@[path]
private lemma satisfiesLocality
  [Category C]
  [HasLimitsOfSize.{x, x} C]
  {D : C → C → Type*} {E : C → Type*} [∀ X Y, FunLike (D X Y) (E X) (E Y)] [ConcreteCategory C D] [(forget C).ReflectsIsomorphisms] [PreservesLimitsOfSize.{x, x} (forget C)]
  {X : TopCat.{x}}
  {ℱ : TopCat.Sheaf C X} :
-- imply
  SatisfiesLocality ℱ.1 :=
-- proof
  _root_.TopCat.Sheaf.satisfiesLocality


-- created on 2026-10-23
-- updated on 2026-12-14
