module
public import Def.Topology.InverseLimit
public import Theorem.Set.InverseLimit
public import Theorem.MathlibExtTest.Topology.InverseLimit.Part3
public import Def.InverseLimitTest.All_Function_FunctionFinS3


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExtTest/Topology/InverseLimit.lean -/
/-!
# Inverse-limit smoke tests

Concrete identity systems over `Fin 2` and `Unit` exercising
`InverseLimit.carrier`, compatibility, closedness, and compactness.
-/
namespace InverseLimitTest

example (a : Fin 3) : (fun _ : Fin 2 => a) ∈ InverseLimit.carrier finId := by
  intro i j _
  rfl

example : IsCompact (InverseLimit.carrier finId) := by
  apply InverseLimit.isCompact_carrier (f := finId)
  intro i j _
  exact continuous_id

end InverseLimitTest
