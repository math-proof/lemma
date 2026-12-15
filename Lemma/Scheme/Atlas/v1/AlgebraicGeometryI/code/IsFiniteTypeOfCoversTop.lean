module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
open CategoryTheory Limits SheafOfModules


public abbrev QuasicoherentData.bind_isFinitePresentation
  {C : Type u}
  [Category.{u} C]
  {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{u}}
  {M : SheafOfModules.{u} R}
  {I : Type u}
  {X : I → C}
  {D : Π i, QuasicoherentData.{u, u, u, u} (M.over (X i))}
-- given
  (hX : J.CoversTop X)
  (hD : ∀ i, (D i).IsFinitePresentation) :
-- imply
  (QuasicoherentData.bind M X hX D).IsFinitePresentation :=
-- proof
  {
    isFinite_presentation := fun ij => {
      isFiniteType_generators := {
        finite := by
          simp only [QuasicoherentData.bind, Presentation.ofIsIso_generators,
            GeneratingSections.ofEpi_I]
          exact ((hD ij.1).isFinite_presentation ij.2).isFiniteType_generators.finite
      }
      isFiniteType_relations := {
        finite := by
          simp only [QuasicoherentData.bind, Presentation.ofIsIso_relations,
            GeneratingSections.ofEpi_I]
          exact ((hD ij.1).isFinite_presentation ij.2).isFiniteType_relations.finite
      }
    }
  }

/--
[QuasicoherentData.bind_isFinitePresentation](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/IsFiniteTypeOfCoversTop.lean)
-/
@[path]
private lemma main
  {C I : Type u} [Category.{u} C]
  {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{u}}
  {M : SheafOfModules.{u} R}
  {X : I → C}
  {D : Π i, QuasicoherentData.{u, u, u, u} (M.over (X i))}
-- given
  (h : J.CoversTop X)
  (h₀ : ∀ i, (D i).IsFinitePresentation) :
-- imply
  (QuasicoherentData.bind M X h D).IsFinitePresentation :=
-- proof
  QuasicoherentData.bind_isFinitePresentation h h₀

public abbrev QuasicoherentData.bind_localGeneratorsData_isFiniteType
  {C : Type u}
  [Category.{u} C]
  {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{u}}
  {M : SheafOfModules.{u} R}
  {I : Type u}
  {X : I → C}
  {D : Π i, QuasicoherentData.{u, u, u, u} (M.over (X i))}
-- given
  (hX : J.CoversTop X)
  (hD : ∀ (i : I) (j : (D i).I), ((D i).presentation j).generators.IsFiniteType) :
-- imply
  (QuasicoherentData.bind M X hX D).localGeneratorsData.IsFiniteType :=
-- proof
  {
    isFiniteType := fun ij => {
      finite := by
        change Finite ((QuasicoherentData.bind M X hX D).presentation ij).generators.I
        simp only [QuasicoherentData.bind, Presentation.ofIsIso_generators,
          GeneratingSections.ofEpi_I]
        exact (hD ij.1 ij.2).finite
    }
  }

/--
[QuasicoherentData.bind_localGeneratorsData_isFiniteType](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/IsFiniteTypeOfCoversTop.lean)
-/
@[path]
private lemma bind_localGeneratorsData_isFiniteType
  {C I : Type u} [Category.{u} C]
  {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{u}}
  {M : SheafOfModules.{u} R}
  {X : I → C}
  {D : Π i, QuasicoherentData.{u, u, u, u} (M.over (X i))}
-- given
  (h : J.CoversTop X)
  (h₀ : ∀ (i : I) (j : (D i).I), ((D i).presentation j).generators.IsFiniteType) :
-- imply
  (QuasicoherentData.bind M X h D).localGeneratorsData.IsFiniteType :=
-- proof
  QuasicoherentData.bind_localGeneratorsData_isFiniteType h h₀

public abbrev IsFinitePresentation.of_coversTop
  {C : Type u}
  [Category.{u} C]
  {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{u}}
  {M : SheafOfModules.{u} R}
  {I : Type u}
  {X : I → C}
  [∀ i, IsFinitePresentation.{u, u, u} (M.over (X i))]
-- given
  (hX : J.CoversTop X) :
-- imply
  IsFinitePresentation.{u, u, u} M := by
-- proof
  have h₂ : ∀ i, ∃ (q : QuasicoherentData.{u, u, u, u} (M.over (X i))), q.IsFinitePresentation :=
    fun i => IsFinitePresentation.exists_quasicoherentData (M.over (X i))
  choose D h₀ using h₂
  refine IsFinitePresentation.mk (M := M) ?_
  exact ⟨QuasicoherentData.bind M X hX D,
    QuasicoherentData.bind_isFinitePresentation (M := M) (X := X) (D := D) hX h₀⟩

/--
[IsFinitePresentation.of_coversTop](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/IsFiniteTypeOfCoversTop.lean)
-/
@[path]
private lemma of_coversTop
  {C I : Type u} [Category.{u} C]
  {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{u}}
  {M : SheafOfModules.{u} R} {X : I → C} [∀ i, IsFinitePresentation.{u, u, u} (M.over (X i))]
-- given
  (h : J.CoversTop X) :
-- imply
  IsFinitePresentation.{u, u, u} M :=
-- proof
  _root_.IsFinitePresentation.of_coversTop h

public abbrev IsFiniteType.of_coversTop_of_isFinitePresentation
  {C : Type u}
  [Category.{u} C]
  {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{u}}
  {M : SheafOfModules.{u} R}
  {I : Type u}
  {X : I → C}
  [hFP : ∀ i, IsFinitePresentation.{u, u, u} (M.over (X i))]
-- given
  (hX : J.CoversTop X) :
-- imply
  IsFiniteType.{u, u, u} M := by
-- proof
  have := IsFinitePresentation.of_coversTop (M := M) (X := X) hX
  infer_instance

/--
[IsFiniteType.of_coversTop_of_isFinitePresentation](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/IsFiniteTypeOfCoversTop.lean)
-/
@[path]
private lemma of_coversTop_of_isFinitePresentation
  {C I : Type u} [Category.{u} C]
  {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{u}}
  {M : SheafOfModules.{u} R} {X : I → C} [∀ i, IsFinitePresentation.{u, u, u} (M.over (X i))]
-- given
  (h : J.CoversTop X) :
-- imply
  IsFiniteType.{u, u, u} M :=
-- proof
  _root_.IsFiniteType.of_coversTop_of_isFinitePresentation h

public abbrev IsFiniteType.of_coversTop_of_isFinitePresentation'
  {C : Type u}
  [Category.{u} C]
  {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{u}}
  {M : SheafOfModules.{u} R}
  {I : Type u}
  {X : I → C}
-- given
  (hX : J.CoversTop X)
  (hFP : ∀ i, IsFinitePresentation.{u, u, u} (M.over (X i))) :
-- imply
  IsFiniteType.{u, u, u} M := by
-- proof
  exact IsFiniteType.of_coversTop_of_isFinitePresentation (M := M) (X := X) (hFP := hFP) hX

/--
[IsFiniteType.of_coversTop_of_isFinitePresentation'](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/IsFiniteTypeOfCoversTop.lean)
-/
@[path]
private lemma of_coversTop_of_isFinitePresentation'
  {C I : Type u} [Category.{u} C]
  {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{u}}
  {M : SheafOfModules.{u} R}
  {X : I → C}
-- given
  (h : J.CoversTop X)
  (h₀ : ∀ i, IsFinitePresentation.{u, u, u} (M.over (X i))) :
-- imply
  IsFiniteType.{u, u, u} M :=
-- proof
  _root_.IsFiniteType.of_coversTop_of_isFinitePresentation' h h₀


-- created on 2026-10-23
-- updated on 2026-12-15
