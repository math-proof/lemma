module
public import Class.HasHodgeData.FunctionNat.Type.DifferentialFormSpace
@[expose] public section


/-- Every compact oriented Riemannian manifold provides Hodge data. -/
noncomputable instance (priority := 100) IsCompactOrientedRiemannian.toHasHodgeData
    {Ω : ℕ → Type*} {VF : Type*} [inst : DifferentialFormSpace Ω VF]
    [hR : IsCompactOrientedRiemannian Ω VF] : HasHodgeData Ω VF where
  codiff := hR.cod
  l2ip := hR.ip
