module
public import Def.NumberTheory.NumberField.Idele.Part4
@[expose] public section


namespace NumberField

/-- The topological idele class group, namely the quotient of the topological idele
group by principal ideles. Upstream `NumberField.IdeleClassGroup` (the quotient of
`𝔸[R, K]ˣ`) is a distinct type. -/
abbrev TopologicalIdeleClassGroup (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K] :=
  (TopologicalIdeleGroup R K) ⧸ (TopologicalIdeleGroup.principalIdeles R K)

end NumberField
