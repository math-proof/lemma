module
public import Def.FC.OpenQuantumProblem35_ame_9_10_open_solution
@[expose] public section


namespace OpenQuantumProblem35

instance {n d : ℕ} : DecidablePred (@IsConstantConfig n d) := by
  intro x
  unfold IsConstantConfig
  infer_instance

end OpenQuantumProblem35
