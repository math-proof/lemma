module

public import Structure.GroupoidMultitensor.ProductMatrixGroupVecData.Function_FunctionFin_Function_Function_Type_InstAddCommMonoidInstModule

@[expose] public section

/-!
# Instances for `ProductMatrixGroupVecData`

The component `AddCommMonoid` / `Module` fields of `ProductMatrixGroupVecData` are only usable as
typeclass instances once their projections are registered, so the registrations live here and are
imported by every `Def/` module that elaborates component linear maps.
-/

attribute [instance] GroupoidMultitensor.ProductMatrixGroupVecData.instAddCommMonoid

attribute [instance] GroupoidMultitensor.ProductMatrixGroupVecData.instModule
