module
public import Def.Combinatorics.Enumerative.MeshPatternRStirling.Part2
@[expose] public section


namespace MetaMathlibExt

instance decMeshWantedZero (k : ℕ) {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Decidable (meshWantedZero k σ) := by
  unfold meshWantedZero
  infer_instance

end MetaMathlibExt
