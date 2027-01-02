module
public import Mathlib
public import Instance.SheafOfModules_Monoidal
set_option autoImplicit false


public section

universe u

open CategoryTheory MonoidalCategory Limits

noncomputable section

namespace AlgebraicGeometry

variable (X : Scheme.{u})


abbrev Scheme.Modules.dual (L : X.Modules) : X.Modules := (ihom L).obj (𝟙_ X.Modules)


end AlgebraicGeometry

end
