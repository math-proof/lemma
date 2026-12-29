module
public import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Abbrev.Analysis.CStarAlgebra.Stinespring
public import Instance.SeminormedAddCommGroup.StinespringPre
public import Instance.InnerProductSpace.Complex.StinespringPre
@[expose] public section


namespace MetaMathlibExt.Stinespring

open scoped CStarAlgebra InnerProduct in
abbrev stinespringK (A H : Type u) [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (φ : A →CP (H →L[ℂ] H)) := UniformSpace.Completion (StinespringPre A H φ)

end MetaMathlibExt.Stinespring
