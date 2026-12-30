module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Instance.v1.Atlas.LieGroups.code.HilbertNoether
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[hilbert_noether_integral](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/HilbertNoether.lean)
-/
@[path]
private lemma main
  [CommRing R]
  [CommRing A]
  [Algebra R A]
  [Group G]
  [Finite G]
  [MulSemiringAction G A]
  [SMulCommClass G R A] :
-- imply
  Algebra.IsIntegral (FixedPoints.subalgebra R A G) A :=
-- proof
  Algebra.IsInvariant.isIntegral _ A G


/--
[hilbert_noether_integral](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/HilbertNoether.lean)
-/
public abbrev hilbert_noether_integral := @_root_.main

/--
[hilbert_noether_module_finite](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/HilbertNoether.lean)
-/
@[path]
private lemma hilbert_noether_module_finite_path
  [CommRing R]
  [CommRing A]
  [Algebra R A]
  [Group G]
  [Finite G]
  [MulSemiringAction G A]
  [SMulCommClass G R A]
  [Algebra.FiniteType R A] :
-- imply
  Module.Finite (FixedPoints.subalgebra R A G) A := by
-- proof
  have : Algebra.IsIntegral (FixedPoints.subalgebra R A G) A :=
    main (R := R) (A := A) (G := G)
  have : Algebra.FiniteType (FixedPoints.subalgebra R A G) A :=
    Algebra.FiniteType.of_restrictScalars_finiteType R (FixedPoints.subalgebra R A G) A
  exact Algebra.IsIntegral.finite


/--
[hilbert_noether_module_finite](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/HilbertNoether.lean)
-/
public abbrev hilbert_noether_module_finite := @_root_.hilbert_noether_module_finite_path

/--
[hilbert_noether_fg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/HilbertNoether.lean)
-/
@[path]
private lemma hilbert_noether_fg_path
  [CommRing R]
  [CommRing A]
  [Algebra R A]
  [Group G]
  [Finite G]
  [MulSemiringAction G A]
  [SMulCommClass G R A]
  [IsNoetherianRing R]
  [Algebra.FiniteType R A] :
-- imply
  Algebra.FiniteType R (FixedPoints.subalgebra R A G) :=
-- proof
  ⟨fg_of_fg_of_fg R (↥(FixedPoints.subalgebra R A G)) A
    (Algebra.FiniteType.out (R := R) (A := A))
    (hilbert_noether_module_finite_path (R := R) (A := A) (G := G)).1
    Subtype.val_injective⟩


-- created on 2026-10-23
-- updated on 2026-12-30