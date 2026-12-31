module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Theorem.RingTheory.LocalRing.ResidueField.DVR.Part2
public import Lemma.Submodule.LocalRing.ResidueField.DVR
open Submodule DVRResidue
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[exists_root_lift_of_adjoin_eq_top](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/LocalRing/ResidueField/DVRFull.lean)
-/
@[path]
private lemma main
  [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [CommRing C] [IsDomain C] [IsDiscreteValuationRing C] [Algebra A B] [Algebra A C] [Module.Finite A B] [Module.Finite A C] [IsLocalHom (algebraMap A B)] [IsLocalHom (algebraMap A C)] [Algebra.Etale A B] [HenselianLocalRing C]
  {b : B}
  {f : IsLocalRing.ResidueField B →ₐ[IsLocalRing.ResidueField A] IsLocalRing.ResidueField C}
-- given
  (h : Algebra.adjoin A {b} = ⊤) :
-- imply
  exists gamma : C, Polynomial.aeval gamma (minpoly A b) = 0 /\
    IsLocalRing.residue C gamma = f (IsLocalRing.residue B b) := by
-- proof
  have hInt : IsIntegral A b := Algebra.IsIntegral.isIntegral b
  let q : Polynomial A := minpoly A b
  let P : Polynomial C := q.map (algebraMap A C)
  let rB : IsLocalRing.ResidueField B := IsLocalRing.residue B b
  let a0 : IsLocalRing.ResidueField C := f rB
  let : Module.Free A B := Module.free_of_flat_of_isLocalRing
  have hPmonic : P.Monic := (minpoly.monic hInt).map _
  have h2 := ((HenselianLocalRing.TFAE C).out 1 2).mp
    (inferInstance : HenselianLocalRing C)
  have hcomp : (IsLocalRing.residue C).comp (algebraMap A C) =
    (algebraMap (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField C)).comp
      (IsLocalRing.residue A) := by
    rw [show algebraMap (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField C) =
      IsLocalRing.ResidueField.map (algebraMap A C) from rfl]
    exact (IsLocalRing.ResidueField.map_comp_residue (algebraMap A C)).symm
  have hred : P.map (IsLocalRing.residue C) =
    (minpoly (IsLocalRing.ResidueField A) rB).map
      (algebraMap (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField C)) := by
    simp only [P, q, Polynomial.map_map]
    rw [hcomp, ← Polynomial.map_map, IsLocalRing.minpoly_map_residue h]
  have hmin : Polynomial.aeval rB (minpoly (IsLocalRing.ResidueField A) rB) = 0 :=
    minpoly.aeval _ _
  have hrootB : ((minpoly (IsLocalRing.ResidueField A) rB).map
    (algebraMap (IsLocalRing.ResidueField A)
      (IsLocalRing.ResidueField B))).IsRoot rB := by
    rwa [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]
  have hbase : f.toRingHom.comp
    (algebraMap (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField B)) =
    algebraMap (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField C) := by
    ext r
    exact f.commutes r
  have hmapEq : (((minpoly (IsLocalRing.ResidueField A) rB).map
    (algebraMap (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField B))).map
    f.toRingHom) =
    (minpoly (IsLocalRing.ResidueField A) rB).map
      (algebraMap (IsLocalRing.ResidueField A)
        (IsLocalRing.ResidueField C)) := by
    rw [Polynomial.map_map, hbase]
  have hrootC' : ((minpoly (IsLocalRing.ResidueField A) rB).map
    (algebraMap (IsLocalRing.ResidueField A)
      (IsLocalRing.ResidueField C))).IsRoot a0 := by
    have h := hrootB.map (f := f.toRingHom)
    rw [hmapEq] at h
    change ((minpoly (IsLocalRing.ResidueField A) rB).map
      (algebraMap (IsLocalRing.ResidueField A)
        (IsLocalRing.ResidueField C))).IsRoot (f.toRingHom rB)
    exact h
  have hP : (P.map (IsLocalRing.residue C)).IsRoot a0 := by
    rwa [hred]
  have hroot0 : P.aeval a0 = 0 := by
    have hPeval : (P.map (IsLocalRing.residue C)).eval a0 = 0 :=
      Polynomial.IsRoot.def.mp hP
    rwa [Polynomial.aeval_def, IsLocalRing.ResidueField.algebraMap_eq,
      ← Polynomial.eval_map]
  have hsep : (minpoly (IsLocalRing.ResidueField A) rB).Separable :=
    Algebra.IsSeparable.isSeparable _ _
  have hsepC : ((minpoly (IsLocalRing.ResidueField A) rB).map
    (algebraMap (IsLocalRing.ResidueField A)
      (IsLocalRing.ResidueField C))).Separable := by
    exact hsep.map
  have hsepP : (P.map (IsLocalRing.residue C)).Separable := by
    rwa [hred]
  have hP_aeval : Polynomial.aeval a0 (P.map (IsLocalRing.residue C)) = 0 := by
    simpa [Polynomial.aeval_def, Polynomial.IsRoot.def] using hP
  have hne := hsepP.aeval_derivative_ne_zero hP_aeval
  have hderiv0 : Polynomial.aeval a0 P.derivative ≠ 0 := by
    simpa [Polynomial.aeval_def, IsLocalRing.ResidueField.algebraMap_eq,
      Polynomial.derivative_map, Polynomial.eval_map] using hne
  obtain ⟨gamma, hroot, hres⟩ := h2 P hPmonic a0 hroot0 hderiv0
  refine ⟨gamma, ?_, hres⟩
  simpa [P, Polynomial.IsRoot.def] using hroot

/--
[residueFieldMapAlgHom_surjective](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/LocalRing/ResidueField/DVRFull.lean)
-/
@[path]
private lemma residueFieldMapAlgHom_surjective_path
  [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [CommRing C] [IsDomain C] [IsDiscreteValuationRing C] [Algebra A B] [Algebra A C] [Module.Finite A B] [Module.Finite A C] [IsLocalHom (algebraMap A B)] [IsLocalHom (algebraMap A C)] [Algebra.Etale A B] [HenselianLocalRing C] :
-- imply
  Function.Surjective
    (residueFieldMapAlgHom (A := A) (B := B) (C := C)) := by
-- proof
  classical
  let : Module.Free A B := Module.free_of_flat_of_isLocalRing
  obtain ⟨b, h⟩ := IsLocalRing.exists_adjoin_eq_top (R := A) (S := B)
  intro f
  obtain ⟨gamma, hgamma, hres⟩ :=
    main (f := f) h
  let hRoot := IsAdjoinRootMonic.mkOfAdjoinEqTop' h
  let phi : B →ₐ[A] C := hRoot.liftHom gamma hgamma
  refine ⟨phi, ?_⟩
  refine AlgHom.ext_of_adjoin_eq_top
    ((IsLocalRing.adjoin_residue_eq_top_iff_adjoin_eq_top b).mpr h) ?_
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  subst hx
  change residueFieldMapAlgHom phi (IsLocalRing.residue B b) = _
  rw [residueFieldMapAlgHom_residue]
  change IsLocalRing.residue C (hRoot.liftHom gamma hgamma b) = _
  have hbetaRoot : hRoot.root = b := by
    dsimp only [hRoot]
    exact IsAdjoinRootMonic.mkOfAdjoinEqTop'_root h
  have hphiBeta : hRoot.liftHom gamma hgamma b = gamma := by
    simpa only [hbetaRoot] using hRoot.liftHom_root hgamma
  rwa [hphiBeta]

/--
[exists_root_lift_of_adjoin_eq_top](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/LocalRing/ResidueField/DVRFull.lean)
-/
public abbrev DVRResidue.exists_root_lift_of_adjoin_eq_top := @_root_.main

/--
[residueFieldMapAlgHom_surjective](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/LocalRing/ResidueField/DVRFull.lean)
-/
public abbrev DVRResidue.residueFieldMapAlgHom_surjective := @_root_.residueFieldMapAlgHom_surjective_path

-- updated on 2026-12-31


-- created on 2026-10-20
-- updated on 2026-12-31
