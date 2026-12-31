module
public import Mathlib.NumberTheory.NumberField.AdeleRing
public import Abbrev.v1.Atlas.NumberTheoryI.code.Adeles
public import Instance.T2Space.Adeles.InfiniteAdeleRing
public import Instance.T2Space.Adeles.FiniteAdeleRing
public import Mathlib.Topology.Algebra.Valued.LocallyCompact


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/Adeles.lean -/
noncomputable section

open NumberField IsDedekindDomain

open scoped TensorProduct

namespace NumberField.Adeles

variable {K : Type*} [Field K] [NumberField K]

open Filter Set Topology

instance adeleRing_t2Space : T2Space (adeleRing (K := K)) :=
  Prod.t2Space

end NumberField.Adeles
end
