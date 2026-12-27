module
public import Def.v1.Atlas.GeometryOfManifolds.code.KahlerManifolds.Part2
public import Instance.v1.Atlas.GeometryOfManifolds.code.HodgeTheory
@[expose] public section
open DifferentialFormSpace


/-- Minimal data required for Hodge theory: a codifferential and a compatible $L^2$
inner product on differential forms. -/
class HasHodgeData (Ω : ℕ → Type*) (VF : Type*)
    [inst : DifferentialFormSpace Ω VF] where
  codiff : @Codifferential Ω VF inst
  l2ip   : @L2InnerProduct Ω VF inst codiff
