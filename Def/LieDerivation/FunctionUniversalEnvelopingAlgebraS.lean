module
public import Def.Algebra.Lie.Ado


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Algebra/Lie/Ado.lean -/
/-
Authors: Adam Kiezun, Muse Spark 1.3, @toskua, Avocado, Codex
-/

attribute [local instance 100] LieRing.ofAssociativeRing

/-!
# Ado's theorem

This file proves Ado's theorem over fields of characteristic zero. It builds finite-dimensional
representations from quotients of universal enveloping algebras, then uses the Levi decomposition.
-/


@[expose]
def LieDerivation.adoExtendDerivation
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (D : LieDerivation K L L) :
    UniversalEnvelopingAlgebra K L →ₗ[K] UniversalEnvelopingAlgebra K L :=
  (LinearMap.snd K (UniversalEnvelopingAlgebra K L)
    (UniversalEnvelopingAlgebra K L)).comp
      (MathlibExt.Algebra.Lie.LandmarkWanted.adoUniversalLift D).toLinearMap
