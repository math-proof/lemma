module
public import Def.v1.Atlas.AlgebraicGeometryI.code.Lec2AffineVarieties.Part2
@[expose] public section


/-- The underlying topological space of `ℙⁿ_k`. -/
noncomputable instance Definition4_ProjectiveSpace_topologicalSpace (k : Type u) [Field k] (n : ℕ) :
    TopologicalSpace (Definition4_ProjectiveSpace k n) :=
  inferInstance
