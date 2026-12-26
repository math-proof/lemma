module
public import Instance.NormedAddCommGroup.Tensor
public import Instance.Module.Type.Tensor
@[expose] public section


/-- `NormedSpace ℝ` for `Tensor ℝ s` using the natural `Module ℝ` instance. -/
noncomputable instance : NormedSpace ℝ (Tensor ℝ s) where
  norm_smul_le r X := by
    show ‖(Tensor.toAddMonoidHom ℝ s) (r • X)‖ ≤ ‖r‖ * ‖(Tensor.toAddMonoidHom ℝ s) X‖
    have key : (Tensor.toAddMonoidHom ℝ s) (r • X) = r • (Tensor.toAddMonoidHom ℝ s) X := by
      funext j
      show (X.data.map (r * ·)).get j = r * (X.data.get j)
      rw [List.Vector.get_map]
    rw [key]
    exact norm_smul_le r ((Tensor.toAddMonoidHom ℝ s) X)
