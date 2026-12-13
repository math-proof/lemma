module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Structure.v1.Atlas.AlgebraicGeometryI.code.CohomologyConnection
open CategoryTheory DerivedFunctorsDefs CohomologyConnection


public abbrev CohomologyConnection.CechToDerivedData.morphisms_unique
  {C : Type u₁} [Category.{v₁} C] [Abelian C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D]
  {d : @CechToDerivedData C _ _ D _ _}
  {m₁ m₂ : d.cech.Morphism d.derived}
-- given
  (h₀ : m₁.η 0 = m₂.η 0) :
-- imply
  ∀ n, m₁.η n = m₂.η n :=
-- proof
  effaceable_morphism_unique (F := d.cech) (G := d.derived)
    d.cech_effaceable h₀

/--
[CechToDerivedData.morphisms_unique](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CohomologyConnection.lean)
-/
@[path]
private lemma main
  {C : Type u₁} [Category.{v₁} C] [Abelian C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D]
  {d : @CechToDerivedData C _ _ D _ _}
  {m₁ m₂ : d.cech.Morphism d.derived}
-- given
  (h₀ : m₁.η 0 = m₂.η 0) :
-- imply
  ∀ n, m₁.η n = m₂.η n :=
-- proof
  d.morphisms_unique h₀

public abbrev CohomologyConnection.CechDerivedComparison.comparison_unique
  {C : Type u₁} [Category.{v₁} C] [Abelian C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D]
  {c : @CechDerivedComparison C _ _ D _ _}
  {m : c.cech.Morphism c.derived}
-- given
  (h₀ : m.η 0 = c.comparison.η 0) :
-- imply
  ∀ n, m.η n = c.comparison.η n :=
-- proof
  c.toCechToDerivedData.morphisms_unique h₀

/--
[CechDerivedComparison.comparison_unique](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CohomologyConnection.lean)
-/
@[path]
private lemma comparison_unique
  {C : Type u₁} [Category.{v₁} C] [Abelian C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D]
  {c : @CechDerivedComparison C _ _ D _ _}
  {m : c.cech.Morphism c.derived}
-- given
  (h₀ : m.η 0 = c.comparison.η 0) :
-- imply
  ∀ n, m.η n = c.comparison.η n :=
-- proof
  c.comparison_unique h₀

public abbrev CohomologyConnection.CechDerivedIsomorphism.forward_unique
  {C : Type u₁} [Category.{v₁} C] [Abelian C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D]
  {i : @CechDerivedIsomorphism C _ _ D _ _}
  {m : i.cech.Morphism i.derived}
-- given
  (h₀ : m.η 0 = i.forward.η 0) :
-- imply
  ∀ n, m.η n = i.forward.η n :=
-- proof
  i.toCechToDerivedData.morphisms_unique h₀

/--
[CechDerivedIsomorphism.forward_unique](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CohomologyConnection.lean)
-/
@[path]
private lemma forward_unique
  {C : Type u₁} [Category.{v₁} C] [Abelian C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D]
  {i : @CechDerivedIsomorphism C _ _ D _ _}
  {m : i.cech.Morphism i.derived}
-- given
  (h₀ : m.η 0 = i.forward.η 0) :
-- imply
  ∀ n, m.η n = i.forward.η n :=
-- proof
  i.forward_unique h₀

public abbrev CohomologyConnection.CechDerivedIsomorphism.backward_unique
  {C : Type u₁} [Category.{v₁} C] [Abelian C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D]
  {i : @CechDerivedIsomorphism C _ _ D _ _}
  {m : i.derived.Morphism i.cech}
-- given
  (h₀ : m.η 0 = i.backward.η 0) :
-- imply
  ∀ n, m.η n = i.backward.η n :=
-- proof
  effaceable_morphism_unique (F := i.derived) (G := i.cech)
    i.derived_effaceable h₀

/--
[CechDerivedIsomorphism.backward_unique](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CohomologyConnection.lean)
-/
@[path]
private lemma backward_unique
  {C : Type u₁} [Category.{v₁} C] [Abelian C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D]
  {i : @CechDerivedIsomorphism C _ _ D _ _}
  {m : i.derived.Morphism i.cech}
-- given
  (h₀ : m.η 0 = i.backward.η 0) :
-- imply
  ∀ n, m.η n = i.backward.η n :=
-- proof
  i.backward_unique h₀


-- created on 2026-10-23
-- updated on 2026-12-13
