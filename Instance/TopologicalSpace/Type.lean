module
public import Instance.CoeSort.Brace.Type
@[expose] public section


namespace HomotopyCategory.HoTop

/-- The topology on the underlying type of an object of `HoTop`. -/
instance (X : HoTop.{u₀}) : TopologicalSpace X := X.str

end HomotopyCategory.HoTop
