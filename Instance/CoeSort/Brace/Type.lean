module
public import Def.v1.Atlas.AlgebraicTopologyI.code.Section5.Part2
@[expose] public section


namespace HomotopyCategory.HoTop

/-- An object of `HoTop` may be coerced to its underlying type. -/
instance : CoeSort HoTop.{u₀} (Type u₀) := ⟨fun X => X.carrier⟩

end HomotopyCategory.HoTop
