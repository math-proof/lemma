import Mathlib
import Initialize.Tactic.Attr.Basic
import Def.v1.Atlas.Buildings.code.GeometricAlgebra.HyperbolicCancellation
import Lemma.Int.OrthogonalSum.eq.Add
open FiniteDimensional Module Int


/--
[IsNondegenerate'_to_Nondegenerate](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/GeometricAlgebra/LagrangianFinrank.lean)
-/
@[path]
private lemma main
  [Field k]
  [AddCommGroup V]
  [Module k V]
  [FiniteDimensional k V]
  {B : LinearMap.BilinForm k V}
-- given
  (h : Garrett.BilinForm.IsNondegenerate' B) :
-- imply
  B.Nondegenerate :=
-- proof
  Garrett.IsNondegenerate'_to_Nondegenerate_inline (k := k) (k₀ := k) h


-- created on 2026-10-23
-- updated on 2027-01-01
