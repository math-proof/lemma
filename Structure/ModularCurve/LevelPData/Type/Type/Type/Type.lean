module
public import Mathlib
@[expose] public section
open WeierstrassCurve Polynomial


namespace ModularCurve

universe u v w
@[ext]
structure LevelPData (A : Type u) where

  xP : A

  yP : A

  xQ : A

  yQ : A

end ModularCurve
