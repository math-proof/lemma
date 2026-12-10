module
public import Structure.v1.Atlas.TensorCategories.code.RegularElement
open Finset FusionRing


/--
[RegularElement.isRegularElement](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/RegularElement.lean)
-/
@[path]
private lemma regularElement_isRegularElement
  [DecidableEq ι]
  [Fintype ι]
  {R : FusionRing ι}
  {fpd : R.FPdimData}
  {reg : R.RegularElement fpd} :
-- imply
  R.IsRegularElement fpd reg.r :=
-- proof
  reg.left_absorb

/--
[IsRegularElement.coeffs_pos_of_regularElement](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/RegularElement.lean)
-/
@[path]
private lemma isRegularElement_coeffs_pos
  [DecidableEq ι]
  [Fintype ι]
  {R : FusionRing ι}
  {fpd : R.FPdimData}
  {reg : R.RegularElement fpd} :
-- imply
  ∀ i, reg.r i > 0 :=
-- proof
  reg.r_pos

/--
[proposition_1_45_8](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/RegularElement.lean)
-/
@[path]
private lemma main
  [DecidableEq ι]
  [Fintype ι]
  {A : FusionRing ι}
  {fpd : A.FPdimData}
  {star : ι → ι}
  {X : ι}
-- given
  (hstar : A.IsAntiAutomorphism star) :
-- imply
  fpd.d (star X) = fpd.d X :=
-- proof
  FusionRing.FPdimData.fpdim_antiAut_invariant (R := A) (fpd := fpd) (ψ := star) (i := X) hstar


-- created on 2026-10-23
-- updated on 2026-12-10
