module
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import Mathlib.Order.RelClasses
public import Mathlib.Tactic.Group
public import Instance.v1.Atlas.Buildings.code.GeometricAlgebra.FlagsParabolics
public import Class.GeometricAlgebra.CompleteFlagPairEquivalenceProperty.Type.Field.Type.AddCommGroup.Module
@[expose] public section


namespace GeometricAlgebra

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
/-- For any flag `F`, any two flags opposite to `F` are conjugate via a linear
automorphism that preserves `F` levelwise. -/
class OppositeSystemsConjugacyProperty (k : Type*) [Field k]
    (V : Type*) [AddCommGroup V] [Module k V] : Prop where
  conjugate_linear : ∀ (F : Flag k V) (F'₁ F'₂ : Flag k V)
    (_h₁ : Flag.isOppositeFlag F F'₁) (_h₂ : Flag.isOppositeFlag F F'₂),
    ∃ (e : V ≃ₗ[k] V) (hlen : F'₁.len = F'₂.len),
      (∀ i : Fin F.len, (F.spaces i).map e.toLinearMap = F.spaces i) ∧
      (∀ i : Fin F'₁.len, (F'₁.spaces i).map e.toLinearMap = F'₂.spaces (i.cast hlen))

end GeometricAlgebra
