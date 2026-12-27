module
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import Mathlib.Order.RelClasses
public import Mathlib.Tactic.Group
public import Instance.v1.Atlas.Buildings.code.GeometricAlgebra.FlagsParabolics
@[expose] public section


namespace GeometricAlgebra

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
/-- Any two same-type pairs of opposite flags `(F₁, F'₁)` and `(F₂, F'₂)` are
linearly equivalent: one linear automorphism of `V` carries both `F₁ ↦ F₂` and
`F'₁ ↦ F'₂` levelwise. -/
class CompleteFlagPairEquivalenceProperty (k : Type*) [Field k]
    (V : Type*) [AddCommGroup V] [Module k V] : Prop where
  equiv_linear : ∀ (F₁ F₂ : Flag k V) (F'₁ F'₂ : Flag k V)
    (_ : Flag.isOppositeFlag F₁ F'₁) (_ : Flag.isOppositeFlag F₂ F'₂),
    F₁.sameType F₂ →
    ∃ (e : V ≃ₗ[k] V) (hlen : F₁.len = F₂.len) (hlen' : F'₁.len = F'₂.len),
      (∀ i : Fin F₁.len, (F₁.spaces i).map e.toLinearMap = F₂.spaces (i.cast hlen)) ∧
      (∀ i : Fin F'₁.len, (F'₁.spaces i).map e.toLinearMap = F'₂.spaces (i.cast hlen'))

end GeometricAlgebra
