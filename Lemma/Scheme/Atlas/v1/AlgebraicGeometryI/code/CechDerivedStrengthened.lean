module
public import Def.v1.Atlas.AlgebraicGeometryI.code.CechDerivedStrengthened.Part2
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open CategoryTheory CategoryTheory.Limits DerivedFunctorsDefs


/--
[compMorphism_η](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CechDerivedStrengthened.lean)
-/
@[path]
private lemma main
  {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D]
  {F G H : CohomDeltaFunctor C D}
-- given
  (m₁ : F.Morphism G) (m₂ : G.Morphism H) (n : ℕ) :
-- imply
  (CohomDeltaFunctor.compMorphism m₁ m₂).η n = m₁.η n ≫ m₂.η n :=
-- proof
  rfl

/--
[roundtrip_eq_id_of_effaceable](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CechDerivedStrengthened.lean)
-/
@[path]
private lemma roundtrip_eq_id_of_effaceable_path
  {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D]
  {F : CohomDeltaFunctor C D}
  {m : F.Morphism F}
-- given
  (h_eff : F.IsEffaceable)
  (h₀ : m.η 0 = 𝟙 (F.T 0)) :
-- imply
  ∀ n, m.η n = 𝟙 (F.T n) := by
-- proof
  intro n
  rw [effaceable_morphism_unique (F := F) (G := F) (m₁ := m) (m₂ := F.idMorphism)
    h_eff (by rw [h₀]; rfl) n]
  rfl

/--
[CechDerivedComparisonData.forward_backward_eq_id](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CechDerivedStrengthened.lean)
-/
@[path]
private lemma forward_backward_eq_id_path
  {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D]
  {n : ℕ}
-- given
  (d : CechDerivedComparisonData (C := C) (D := D)) :
-- imply
  d.forward.η n ≫ d.backward.η n = 𝟙 (d.cech.T n) :=
-- proof
  roundtrip_eq_id_of_effaceable_path (F := d.cech)
    (m := CohomDeltaFunctor.compMorphism d.forward d.backward)
    d.cech_effaceable d.forward_backward_zero n

/--
[CechDerivedComparisonData.backward_forward_eq_id](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CechDerivedStrengthened.lean)
-/
@[path]
private lemma backward_forward_eq_id_path
  {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D]
  {n : ℕ}
-- given
  (d : CechDerivedComparisonData (C := C) (D := D)) :
-- imply
  d.backward.η n ≫ d.forward.η n = 𝟙 (d.derived.T n) :=
-- proof
  roundtrip_eq_id_of_effaceable_path (F := d.derived)
    (m := CohomDeltaFunctor.compMorphism d.backward d.forward)
    d.derived_effaceable d.backward_forward_zero n

/--
[CechDerivedComparisonData.forward_isIso](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CechDerivedStrengthened.lean)
-/
@[path]
private lemma forward_isIso_path
  {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D]
  {n : ℕ}
-- given
  (d : CechDerivedComparisonData (C := C) (D := D)) :
-- imply
  IsIso (d.forward.η n) := by
-- proof
  refine ⟨⟨d.backward.η n, ?_, ?_⟩⟩
  · exact forward_backward_eq_id_path (n := n) d
  · exact backward_forward_eq_id_path (n := n) d

/--
[CechDerivedComparisonData.backward_isIso](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CechDerivedStrengthened.lean)
-/
@[path]
private lemma backward_isIso_path
  {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D]
  {n : ℕ}
-- given
  (d : CechDerivedComparisonData (C := C) (D := D)) :
-- imply
  IsIso (d.backward.η n) := by
-- proof
  refine ⟨⟨d.forward.η n, ?_, ?_⟩⟩
  · exact backward_forward_eq_id_path (n := n) d
  · exact forward_backward_eq_id_path (n := n) d

/--
[CechDerivedComparisonData.comparison_unique](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CechDerivedStrengthened.lean)
-/
@[path]
private lemma comparison_unique_path
  {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D]
  {d : CechDerivedComparisonData (C := C) (D := D)}
  {m : d.cech.Morphism d.derived}
-- given
  (h₀ : m.η 0 = d.forward.η 0) :
-- imply
  ∀ n, m.η n = d.forward.η n :=
-- proof
  effaceable_morphism_unique (F := d.cech) (G := d.derived) (m₁ := m) (m₂ := d.forward)
    d.cech_effaceable h₀

/--
[CechDerivedComparisonData.inverse_unique](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CechDerivedStrengthened.lean)
-/
@[path]
private lemma inverse_unique_path
  {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D]
  {d : CechDerivedComparisonData (C := C) (D := D)}
  {m : d.derived.Morphism d.cech}
-- given
  (h₀ : m.η 0 = d.backward.η 0) :
-- imply
  ∀ n, m.η n = d.backward.η n :=
-- proof
  effaceable_morphism_unique (F := d.derived) (G := d.cech) (m₁ := m) (m₂ := d.backward)
    d.derived_effaceable h₀

/--
[CechDerivedFullComparison.forward_isIso](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CechDerivedStrengthened.lean)
-/
@[path]
private lemma full_forward_isIso_path
  {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D]
  {n : ℕ}
-- given
  (c : CechDerivedFullComparison (C := C) (D := D)) :
-- imply
  IsIso (c.forward.η n) :=
-- proof
  forward_isIso_path (n := n) c.toComparisonData

/--
[CohomDeltaFunctor.compMorphism_](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CechDerivedStrengthened.lean)
-/
@[path]
private lemma compMorphism_eq_path
  {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D]
  {F G H : CohomDeltaFunctor C D}
  {m₁ : F.Morphism G}
  {m₂ : G.Morphism H}
  {n : ℕ} :
-- imply
  (CohomDeltaFunctor.compMorphism m₁ m₂).η n = m₁.η n ≫ m₂.η n :=
-- proof
  main m₁ m₂ n


@[simp]
public abbrev DerivedFunctorsDefs.CohomDeltaFunctor.compMorphism_η
  {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D]
  {F G H : CohomDeltaFunctor C D}
  (m₁ : F.Morphism G) (m₂ : G.Morphism H) (n : ℕ) :
  (CohomDeltaFunctor.compMorphism m₁ m₂).η n = m₁.η n ≫ m₂.η n :=
  main m₁ m₂ n

public abbrev CechDerivedComparison.roundtrip_eq_id_of_effaceable
  {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D]
  {F : CohomDeltaFunctor C D}
  {m : F.Morphism F}
  (hF : F.IsEffaceable)
  (h₀ : m.η 0 = 𝟙 (F.T 0)) :
  ∀ n, m.η n = 𝟙 (F.T n) :=
  roundtrip_eq_id_of_effaceable_path hF h₀

public abbrev CechDerivedComparisonData.forward_backward_eq_id
  {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D]
  {n : ℕ}
  (data : CechDerivedComparisonData (C := C) (D := D)) :
  data.forward.η n ≫ data.backward.η n = 𝟙 (data.cech.T n) :=
  forward_backward_eq_id_path data

public abbrev CechDerivedComparisonData.backward_forward_eq_id
  {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D]
  {n : ℕ}
  (data : CechDerivedComparisonData (C := C) (D := D)) :
  data.backward.η n ≫ data.forward.η n = 𝟙 (data.derived.T n) :=
  backward_forward_eq_id_path data

public abbrev CechDerivedComparisonData.forward_isIso
  {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D]
  {n : ℕ}
  (data : CechDerivedComparisonData (C := C) (D := D)) :
  IsIso (data.forward.η n) :=
  forward_isIso_path data

public abbrev CechDerivedComparisonData.backward_isIso
  {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D]
  {n : ℕ}
  (data : CechDerivedComparisonData (C := C) (D := D)) :
  IsIso (data.backward.η n) :=
  backward_isIso_path data

public abbrev CechDerivedComparisonData.comparison_unique
  {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D]
  (data : CechDerivedComparisonData (C := C) (D := D))
  {m : data.cech.Morphism data.derived}
  (h₀ : m.η 0 = data.forward.η 0) :
  ∀ n, m.η n = data.forward.η n :=
  comparison_unique_path (d := data) h₀

public abbrev CechDerivedComparisonData.inverse_unique
  {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D]
  (data : CechDerivedComparisonData (C := C) (D := D))
  {m : data.derived.Morphism data.cech}
  (h₀ : m.η 0 = data.backward.η 0) :
  ∀ n, m.η n = data.backward.η n :=
  inverse_unique_path (d := data) h₀

set_option linter.unusedVariables false in
public abbrev CechDerivedFullComparison.forward_isIso
  {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D]
  {n : ℕ}
  (data : CechDerivedComparisonData (C := C) (D := D))
  (comp : CechDerivedFullComparison (C := C) (D := D)) :
  IsIso (comp.forward.η n) :=
  full_forward_isIso_path comp

set_option linter.style.nameCheck false in
public abbrev compMorphism__eq
  {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D]
  {F G H : CohomDeltaFunctor C D}
  {m₁ : F.Morphism G}
  {m₂ : G.Morphism H}
  {n : ℕ} :
  (CohomDeltaFunctor.compMorphism m₁ m₂).η n = m₁.η n ≫ m₂.η n :=
  compMorphism_eq_path


-- created on 2026-10-23
-- updated on 2026-12-23
