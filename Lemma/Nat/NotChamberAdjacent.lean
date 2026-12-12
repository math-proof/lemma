module
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.Buildings.code.ChamberComplex.CoxeterComplex.Part2
open CoxeterComplex


/--
[chamberAdjacent_irrefl](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/ChamberComplex/CoxeterComplex.lean)
-/
@[path]
private lemma main
  [DecidableEq B]
  [Fintype B]
  {M : CoxeterMatrix B}
  {w : M.Group} :
-- imply
  ¬ChamberAdjacent M w w :=
-- proof
  fun ⟨h, _⟩ => h rfl

/--
[isGallery_nil](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/ChamberComplex/CoxeterComplex.lean)
-/
@[path]
private lemma isGallery_nil
  [DecidableEq B]
  [Fintype B]
  {M : CoxeterMatrix B} :
-- imply
  IsGallery M ([] : List M.Group) :=
-- proof
  trivial

/--
[isGallery_singleton](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/ChamberComplex/CoxeterComplex.lean)
-/
@[path]
private lemma isGallery_singleton
  [DecidableEq B]
  [Fintype B]
  {M : CoxeterMatrix B}
  {w : M.Group} :
-- imply
  IsGallery M [w] :=
-- proof
  trivial

/--
[isGallery_cons](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/ChamberComplex/CoxeterComplex.lean)
-/
@[path]
private lemma isGallery_cons
  [DecidableEq B]
  [Fintype B]
  {M : CoxeterMatrix B}
  {w w' : M.Group}
  {l : List M.Group}
-- given
  (h : IsGallery M (w :: w' :: l)) :
-- imply
  ChamberAdjacent M w w' ∧ IsGallery M (w' :: l) :=
-- proof
  h

/--
[Simplex.isFaceOf_refl](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/ChamberComplex/CoxeterComplex.lean)
-/
@[path]
private lemma isFaceOf_refl
  [DecidableEq B]
  [Fintype B]
  {M : CoxeterMatrix B}
  {σ : Simplex M} :
-- imply
  σ.IsFaceOf M σ :=
-- proof
  ⟨Finset.Subset.refl _, ⟨1, by simp, Subgroup.one_mem _⟩⟩


-- created on 2026-10-24
-- updated on 2026-12-12
