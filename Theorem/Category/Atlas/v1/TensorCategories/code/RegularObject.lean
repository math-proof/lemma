module

public import Mathlib
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Abbrev.FiniteTensorCategoryFPData.FormalProjectiveSumI

public section

open FiniteTensorCategoryFPData


namespace FiniteTensorCategoryFPData

/--
[regularObject_coeff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/RegularObject.lean)
-/
public theorem regularObject_coeff
  {D : FiniteTensorCategoryFPData}
  {i : D.I} :
-- imply
  D.regularObject.coeff i = D.fpDimSimple i := by
-- proof
  classical
  simp [regularObject, FormalProjectiveSum.coeff, FormalProjectiveSum.basis, Finsupp.single_apply]

end FiniteTensorCategoryFPData

namespace FiniteTensorCategoryFPData

/--
[fpdimRegularObject_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/RegularObject.lean)
-/
public theorem fpdimRegularObject_eq
  {D : FiniteTensorCategoryFPData} :
-- imply
  D.fpdimRegularObject = ∑ i : D.I, D.fpDimSimple i * D.fpDimProjCover i := by
-- proof
  simp [fpdimRegularObject, FormalProjectiveSum.fpdim, regularObject_coeff]

end FiniteTensorCategoryFPData


-- created on 2026-10-23
