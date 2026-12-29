module
public import Abbrev.v1.Atlas.ArithmeticGeometry.code.GaloisCohomology.Part2
@[expose] public section


section

variable {G A : Type*} [Group G] [AddCommGroup A] [DistribMulAction G A]

/-- The Krull topology on the absolute Galois group: open subgroups are stabilizers of finite
extensions. -/
noncomputable instance absGaloisGroupTopologicalSpace (k : Type*) [Field k] :
    TopologicalSpace (AbsGaloisGroup k) :=
  krullTopology k (AlgebraicClosure k)

end
