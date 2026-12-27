module
public import Def.v1.Atlas.GeometryOfManifolds.code.KahlerManifolds.Part2
public import Def.v1.Atlas.GeometryOfManifolds.code.HodgeTheory.Part7
@[expose] public section
open DifferentialFormSpace


/-- A predicate giving the Sobolev regularity scale $H^s$ for differential forms. -/
class HasSobolevSpaces (Ω : ℕ → Type*) (VF : Type*) [DifferentialFormSpace Ω VF] where
  IsSobolevRegular : ℕ → ∀ {p : ℕ}, Ω (p + 1) → Prop
