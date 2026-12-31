module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Theorem.RingTheory.LocalRing.ResidueField.DVR.Part2
open DVRResidue AlgHom
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[isLocalHom_of_isDiscreteValuationRing](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/LocalRing/ResidueField/DVR.lean)
-/
@[path]
private lemma main
  [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [CommRing C] [IsDomain C] [IsDiscreteValuationRing C] [CommRing D] [IsDomain D] [IsDiscreteValuationRing D] [Algebra A B] [Algebra A C] [Algebra A D] [Module.Finite A B] [Module.Finite A C] [Module.Finite A D] [IsLocalHom (algebraMap A B)] [IsLocalHom (algebraMap A C)] [IsLocalHom (algebraMap A D)]
  {f : B →ₐ[A] C} :
-- imply
  IsLocalHom f := by
-- proof
  apply DVRResidue.AlgHom.isLocalHom_of_isDiscreteValuationRing f

/--
[residueFieldMapAlgHom_residue](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/LocalRing/ResidueField/DVR.lean)
-/
@[path]
private lemma residueFieldMapAlgHom_residue_eq_path
  [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [CommRing C] [IsDomain C] [IsDiscreteValuationRing C] [CommRing D] [IsDomain D] [IsDiscreteValuationRing D] [Algebra A B] [Algebra A C] [Algebra A D] [Module.Finite A B] [Module.Finite A C] [Module.Finite A D] [IsLocalHom (algebraMap A B)] [IsLocalHom (algebraMap A C)] [IsLocalHom (algebraMap A D)]
  {f : B →ₐ[A] C}
  {b : B} :
-- imply
  residueFieldMapAlgHom f (IsLocalRing.residue B b) =
    IsLocalRing.residue C (f b) := by
-- proof
  apply DVRResidue.residueFieldMapAlgHom_residue f b

/--
[residueFieldMapAlgHom_id](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/LocalRing/ResidueField/DVR.lean)
-/
@[path]
private lemma residueFieldMapAlgHom_id_eq_path
  [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [CommRing C] [IsDomain C] [IsDiscreteValuationRing C] [CommRing D] [IsDomain D] [IsDiscreteValuationRing D] [Algebra A B] [Algebra A C] [Algebra A D] [Module.Finite A B] [Module.Finite A C] [Module.Finite A D] [IsLocalHom (algebraMap A B)] [IsLocalHom (algebraMap A C)] [IsLocalHom (algebraMap A D)] :
-- imply
  residueFieldMapAlgHom (AlgHom.id A B) = AlgHom.id _ _ := by
-- proof
  apply DVRResidue.residueFieldMapAlgHom_id

/--
[residueFieldMapAlgHom_comp](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/LocalRing/ResidueField/DVR.lean)
-/
@[path]
private lemma residueFieldMapAlgHom_comp_eq_path
  [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [CommRing C] [IsDomain C] [IsDiscreteValuationRing C] [CommRing D] [IsDomain D] [IsDiscreteValuationRing D] [Algebra A B] [Algebra A C] [Algebra A D] [Module.Finite A B] [Module.Finite A C] [Module.Finite A D] [IsLocalHom (algebraMap A B)] [IsLocalHom (algebraMap A C)] [IsLocalHom (algebraMap A D)]
  {f : B →ₐ[A] C}
  {g : C →ₐ[A] D} :
-- imply
  residueFieldMapAlgHom (g.comp f) =
    (residueFieldMapAlgHom g).comp (residueFieldMapAlgHom f) := by
-- proof
  apply DVRResidue.residueFieldMapAlgHom_comp f g

/--
[residueFieldMapAlgHom_injective](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/LocalRing/ResidueField/DVR.lean)
-/
@[path]
private lemma residueFieldMapAlgHom_injective_eq_path
  [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [CommRing C] [IsDomain C] [IsDiscreteValuationRing C] [CommRing D] [IsDomain D] [IsDiscreteValuationRing D] [Algebra A B] [Algebra A C] [Algebra A D] [Module.Finite A B] [Module.Finite A C] [Module.Finite A D] [IsLocalHom (algebraMap A B)] [IsLocalHom (algebraMap A C)] [IsLocalHom (algebraMap A D)] [Algebra.FormallyUnramified A B] :
-- imply
  Function.Injective
    (residueFieldMapAlgHom (A := A) (B := B) (C := C)) := by
-- proof
  apply DVRResidue.residueFieldMapAlgHom_injective

/--
[isLocalHom_of_isDiscreteValuationRing](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/LocalRing/ResidueField/DVR.lean)
-/
public abbrev isLocalHom_of_isDiscreteValuationRing_eq := @_root_.main

/--
[residueFieldMapAlgHom_residue](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/LocalRing/ResidueField/DVR.lean)
-/
public abbrev residueFieldMapAlgHom_residue_eq := @_root_.residueFieldMapAlgHom_residue_eq_path

/--
[residueFieldMapAlgHom_id](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/LocalRing/ResidueField/DVR.lean)
-/
public abbrev residueFieldMapAlgHom_id_eq := @_root_.residueFieldMapAlgHom_id_eq_path

/--
[residueFieldMapAlgHom_comp](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/LocalRing/ResidueField/DVR.lean)
-/
public abbrev residueFieldMapAlgHom_comp_eq := @_root_.residueFieldMapAlgHom_comp_eq_path


-- created on 2026-10-20
-- updated on 2026-12-31
