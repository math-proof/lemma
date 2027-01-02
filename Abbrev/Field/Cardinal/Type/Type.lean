module
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
@[expose] public section


/-- The transcendence degree of a field extension `L/K`, as a cardinal. -/
noncomputable abbrev Field.transcendenceDegree.{u}
    (K : Type u) (L : Type*) [Field K] [Field L] [Algebra K L] : Cardinal :=
  Algebra.trdeg K L
