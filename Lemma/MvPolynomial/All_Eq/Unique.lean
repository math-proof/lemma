module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.AlgebraNotes.code.Polynomials
public section


/--
[polynomial_mapping_property](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/Polynomials.lean)
-/
@[path]
private lemma main
  [CommRing R]
  [CommRing S]
  {φ : R →+* S}
  {α : σ → S} :
-- imply
  (∃! ψ : MvPolynomial σ R →+* S, (∀ r : R, ψ (MvPolynomial.C r) = φ r) ∧ (∀ i : σ, ψ (MvPolynomial.X i) = α i)) := by
-- proof
  refine ⟨MvPolynomial.eval₂Hom φ α, ⟨MvPolynomial.eval₂Hom_C φ α, MvPolynomial.eval₂Hom_X' φ α⟩, ?_⟩
  intro ψ ⟨hC, hX⟩
  exact MvPolynomial.ringHom_ext (fun r => by rw [hC, MvPolynomial.eval₂Hom_C]) (fun i => by rw [hX, MvPolynomial.eval₂Hom_X'])


-- created on 2026-10-23
-- updated on 2026-11-30
