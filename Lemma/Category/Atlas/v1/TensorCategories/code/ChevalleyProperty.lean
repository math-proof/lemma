module
import all Def.v1.Atlas.TensorCategories.code.ChevalleyProperty.Part2
public import Def.v1.Atlas.TensorCategories.code.SemisimpleMultitensor.Part6
public import Theorem.Category.Atlas.v1.TensorCategories.code.SemisimpleMultitensor
public import Def.v1.Atlas.TensorCategories.code.ChevalleyProperty.Part2
public import Structure.CategoryTheory.IsHopfAlgebraFiltration.All_Imp_ImpLeSLoewyLength
public import Structure.CategoryTheory.IsFullHopfAlgebraFiltration.IsHopfAlgebraFiltration_LD.All_IffLeSLoewyLength
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open CategoryTheory MonoidalCategory CategoryTheory.Limits


/--
[LoewyLengthData.loewyLength_spec](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/ChevalleyProperty.lean)
-/
@[path]
private lemma main
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasZeroMorphisms C]
  {L : LoewyLengthData C}
  {X : C} :
-- imply
  L.hasSemisimpleFiltration X (L.loewyLength X) := by
-- proof
  let _ := L.hasSemisimpleFiltration_dec X
  exact Nat.find_spec (L.hasSemisimpleFiltration_exists X)

/--
[LoewyLengthData.loewyLength_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/ChevalleyProperty.lean)
-/
@[path]
private lemma loewyLength_le_aux
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasZeroMorphisms C]
  {L : LoewyLengthData C}
  {X : C}
  {n : ℕ}
-- given
  (h : L.hasSemisimpleFiltration X n) :
-- imply
  L.loewyLength X ≤ n := by
-- proof
  let _ := L.hasSemisimpleFiltration_dec X
  exact Nat.find_le (h := L.hasSemisimpleFiltration_exists X) h

/--
[LoewyLengthData.loewyLength_pos](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/ChevalleyProperty.lean)
-/
@[path]
private lemma loewyLength_pos_aux
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasZeroMorphisms C]
  {L : LoewyLengthData C}
  {X : C} :
-- imply
  L.loewyLength X ≥ 1 :=
-- proof
  L.hasSemisimpleFiltration_pos X _ (main (L := L) (X := X))

/--
[LoewyLengthData.loewyLength_tensor_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/ChevalleyProperty.lean)
-/
@[path]
private lemma loewyLength_tensor_le_aux
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasZeroMorphisms C] [HasChevalleyProperty C]
  {L : LoewyLengthData C}
  {X Y : C} :
-- imply
  L.loewyLength (X ⊗ Y) ≤ L.loewyLength X + L.loewyLength Y - 1 := by
-- proof
  have hX := main (L := L) (X := X)
  have hY := main (L := L) (X := Y)
  have hXpos := loewyLength_pos_aux (L := L) (X := X)
  have hYpos := loewyLength_pos_aux (L := L) (X := Y)
  let fX := L.toFiltration X _ hX
  let fY := L.toFiltration Y _ hY
  obtain ⟨candidateGP, hdecomp, hvalid⟩ :=
    L.filtration_tensor X Y _ _ hXpos hYpos fX fY
  apply loewyLength_le_aux (L := L) (X := X ⊗ Y)
  apply hvalid
  intro r
  obtain ⟨k, pairs, hb, hpairs_are_tensors, ⟨iso_r⟩⟩ := hdecomp r
  apply isSemisimpleObject_of_iso (i := iso_r)
  apply L.semisimple_biproduct pairs hb
  intro p
  obtain ⟨i, j, heq⟩ := hpairs_are_tensors p
  rw [heq]
  exact HasChevalleyProperty.tensor_semisimple _ _
    (fX.gradedPiece_semisimple i) (fY.gradedPiece_semisimple j)

/--
[LoewyLengthData.loewyLength_tensor_le'](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/ChevalleyProperty.lean)
-/
@[path]
private lemma loewyLength_tensor_le_prime_aux
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasZeroMorphisms C] [HasChevalleyProperty C]
  {L : LoewyLengthData C}
  {X Y : C} :
-- imply
  L.loewyLength (X ⊗ Y) + 1 ≤ L.loewyLength X + L.loewyLength Y := by
-- proof
  have h := loewyLength_tensor_le_aux (L := L) (X := X) (Y := Y)
  have hX := loewyLength_pos_aux (L := L) (X := X)
  have hY := loewyLength_pos_aux (L := L) (X := Y)
  omega

/--
[Proposition_1_31_3](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/ChevalleyProperty.lean)
-/
@[path]
private lemma proposition_1_31_3_aux
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasZeroMorphisms C] [HasChevalleyProperty C]
  {L : LoewyLengthData C}
  {X Y : C} :
-- imply
  L.loewyLength (X ⊗ Y) ≤ L.loewyLength X + L.loewyLength Y - 1 :=
-- proof
  loewyLength_tensor_le_aux (L := L) (X := X) (Y := Y)

/--
[pointed_coradicalFiltration_isHopfAlgebraFiltration](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/ChevalleyProperty.lean)
-/
@[path]
private lemma pointed_coradicalFiltration_isHopfAlgebraFiltration_aux
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasZeroMorphisms C] [HasChevalleyProperty C]
  {L : LoewyLengthData C} :
-- imply
  IsHopfAlgebraFiltration C L := by
-- proof
    constructor
    intro X Y i j hi hj
    have h := loewyLength_tensor_le_aux (L := L) (X := X) (Y := Y)
    have hX := loewyLength_pos_aux (L := L) (X := X)
    have hY := loewyLength_pos_aux (L := L) (X := Y)
    omega


public abbrev CategoryTheory.LoewyLengthData.loewyLength_spec := @main

public abbrev CategoryTheory.LoewyLengthData.loewyLength_le := @loewyLength_le_aux

public abbrev CategoryTheory.LoewyLengthData.loewyLength_pos := @loewyLength_pos_aux

public abbrev CategoryTheory.LoewyLengthData.loewyLength_tensor_le := @loewyLength_tensor_le_aux

public abbrev CategoryTheory.LoewyLengthData.loewyLength_tensor_le' := @loewyLength_tensor_le_prime_aux

public abbrev CategoryTheory.Proposition_1_31_3 := @proposition_1_31_3_aux

public abbrev CategoryTheory.pointed_coradicalFiltration_isHopfAlgebraFiltration :=
  @pointed_coradicalFiltration_isHopfAlgebraFiltration_aux


-- created on 2026-10-23
-- updated on 2027-01-01
