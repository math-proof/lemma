module
public import Def.Analysis.Calculus.Blumberg.Part3
@[expose] public section


def MetaMathlibExt.blumInv (f : ℝ → ℝ) (s : Finset ℝ × Finset (ℕ × ℤ × ℝ × ℝ)) :
    Prop :=
  (∀ d ∈ s.1, blumGood f d ∧ d ∉ blumDyadic) ∧
  (∀ ℓ ∈ s.2, ∀ d ∈ s.1, d ∈ blumDyI ℓ.1 ℓ.2.1 →
    dist (f d) ℓ.2.2.1 < ℓ.2.2.2) ∧
  (∀ ℓ ∈ s.2, ∀ ℓ' ∈ s.2, blumDyI ℓ.1 ℓ.2.1 ⊆ blumDyI ℓ'.1 ℓ'.2.1 →
    Metric.ball ℓ.2.2.1 ℓ.2.2.2 ⊆ Metric.ball ℓ'.2.2.1 ℓ'.2.2.2) ∧
  (∀ ℓ ∈ s.2, ∀ V : Set ℝ, IsOpen V → V.Nonempty → V ⊆ blumDyI ℓ.1 ℓ.2.1 →
    ¬ IsMeagre ((f ⁻¹' Metric.ball ℓ.2.2.1 ℓ.2.2.2) ∩ V))
