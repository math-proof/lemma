import Mathlib
import Initialize.Tactic.Attr.Basic

open CategoryTheory AlgebraicGeometry

/--
[AlgebraicGeometry_isIso_of_isOpenImmersion_of_isClosedImmersion_of_section_of_isConnected_fibres](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_AlgebraicGeometry_isIso_of_isOpenImmersion_of_isClosedImmersion_of_section_of_isConnected_fibres.lean)
-/

private lemma  eq_univ_of_isClopen_of_section {X S : Scheme.{u}} (g : X ⟶ S) (Z : Set X) (h₀ : IsClopen Z)
    (h₁ : ∀ s : S, _root_.IsPreconnected (g.base ⁻¹' {s}))
    (σ : S ⟶ X) (h₂ : σ ≫ g = 𝟙 S) (h₃ : ∀ s : S, σ.base s ∈ Z) : Z = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  have hfib : (g.base ⁻¹' {g.base x}) ⊆ Z := by
    refine (h₁ (g.base x)).subset_isClopen h₀ ⟨σ.base (g.base x), ?_, h₃ _⟩
    show g.base (σ.base (g.base x)) = g.base x
    have := congrArg (fun φ => φ.base (g.base x)) h₂
    simpa using this
  exact hfib (Set.mem_preimage.2 rfl)
@[path]
private lemma main
  {X Y Z : Scheme}
  {p : X ⟶ Y}
  {e : Y ⟶ X}
  {ι : Z ⟶ X} [IsOpenImmersion ι] [IsClosedImmersion ι]
-- given
  (h₁ : ∀ y : Y, _root_.IsConnected (p.base ⁻¹' {y}))
  (h₄ : e ≫ p = 𝟙 Y)
  (h₀ : ∃ e₀ : Y ⟶ Z, e₀ ≫ ι = e) :
-- imply
  IsIso ι := by
-- proof
  obtain ⟨e₀, he₀⟩ := h₀
  have hrange : Set.range ι.base = Set.univ := by
    refine eq_univ_of_isClopen_of_section p (Set.range ι.base)
      ⟨ι.isClosedEmbedding.isClosed_range, ι.isOpenEmbedding.isOpen_range⟩
      (fun y => (h₁ y).isPreconnected) e h₄ (fun y => ?_)
    refine ⟨e₀.base y, ?_⟩
    have := congrArg (fun φ => φ.base y) he₀
    simpa using this
  have : Surjective ι := ⟨Set.range_eq_univ.1 hrange⟩
  exact (isIso_iff_isOpenImmersion_and_surjective ι).mpr ⟨inferInstance, inferInstance⟩


-- created on 2026-10-05
-- updated on 2027-01-01
