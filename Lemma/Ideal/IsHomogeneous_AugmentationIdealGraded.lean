module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
public section


@[path]
private lemma main
  [CommRing k]
  [CommRing S]
  [Algebra k S]
  {𝒮 : ℕ → Submodule k S}
  [GradedAlgebra 𝒮] :
-- imply
  Ideal.IsHomogeneous 𝒮 (Ideal.span (⋃ (i : ℕ) (_ : 0 < i), (𝒮 i : Set S))) := by
-- proof
  apply Ideal.homogeneous_span
  intro x hx
  simp only [Set.mem_iUnion] at hx
  obtain ⟨i, _, hxi⟩ := hx
  exact ⟨i, hxi⟩


-- created on 2026-10-24
-- updated on 2026-11-29
