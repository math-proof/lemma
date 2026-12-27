import Mathlib
import Initialize.Tactic.Attr.Basic
import Theorem.MathlibExtTest.RingTheory.GradedAlgebra.MultigradedPoincareFiniteSupport.Part7
open scoped DirectSum
open CategoryTheory CategoryTheory.Limits


namespace MathlibExtTest.RingTheory.GradedAlgebra.MultigradedPoincareFiniteSupport

/--
[basisFinite](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExtTest/RingTheory/GradedAlgebra/MultigradedPoincareFiniteSupport.lean)
-/
lemma basisFinite (i : ℕ) : Finite (ι i) :=
  inferInstance

end MathlibExtTest.RingTheory.GradedAlgebra.MultigradedPoincareFiniteSupport

namespace MathlibExtTest.RingTheory.GradedAlgebra.MultigradedPoincareFiniteSupport

/--
[basisEmptyAbove](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExtTest/RingTheory/GradedAlgebra/MultigradedPoincareFiniteSupport.lean)
-/
lemma basisEmptyAbove (i : ℕ) (_ : 0 < i) : IsEmpty (ι i) :=
  inferInstance

end MathlibExtTest.RingTheory.GradedAlgebra.MultigradedPoincareFiniteSupport

namespace MathlibExtTest.RingTheory.GradedAlgebra.MultigradedPoincareFiniteSupport

/--
[poincareCoefficients_finiteSupport](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExtTest/RingTheory/GradedAlgebra/MultigradedPoincareFiniteSupport.lean)
basis index type is empty, hence finite and empty above bound `0`. -/
lemma poincareCoefficients_finiteSupport :
  Function.HasFiniteSupport (MetaMathlibExt.multigradedPoincareCoefficients bc) :=
  MetaMathlibExt.multigradedPoincareCoefficients_hasFiniteSupport_of_finiteResolution
    bc 0 basisFinite basisEmptyAbove

end MathlibExtTest.RingTheory.GradedAlgebra.MultigradedPoincareFiniteSupport


-- created on 2026-10-23
-- updated on 2026-12-27
