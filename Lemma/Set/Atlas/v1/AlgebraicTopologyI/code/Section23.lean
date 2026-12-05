module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.AlgebraicTopologyI.code.Section23.Part2
open CategoryTheory AlgebraicTopology TensorProduct Module Module.DirectLimit


/--
[directLimit_lift_bijective_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/Section23.lean)
-/
@[path]
private lemma main
  [Ring R] [AddCommGroup L] [Module R L]
  [Preorder ι] [DecidableEq ι] [Nonempty ι] [IsDirectedOrder ι]
  {G : ι → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module R (G i)]
  {f : ∀ i j, i ≤ j → G i →ₗ[R] G j} [DirectedSystem G fun i j h => f i j h]
-- given
  (g : ∀ i, G i →ₗ[R] L)
  (Hg : ∀ i j hij x, g j (f i j hij x) = g i x) :
-- imply
  Function.Bijective (lift R ι G f g Hg) ↔ ((∀ x : L, ∃ i, ∃ xᵢ : G i, g i xᵢ = x) ∧ (∀ i (xᵢ : G i), g i xᵢ = 0 → ∃ j, ∃ hij : i ≤ j, f i j hij xᵢ = 0)) := by
-- proof
  constructor
  ·
    intro h
    obtain ⟨hinj, hsurj⟩ := h
    constructor
    ·
      intro x
      obtain ⟨z, hz⟩ := hsurj x
      obtain ⟨i, xi, hxi⟩ := exists_of z
      exact ⟨i, xi, by rw [← hz, ← hxi, lift_of]⟩
    ·
      intro i xi hgi
      apply of.zero_exact
      apply hinj
      rw [lift_of, hgi, map_zero]
  ·
    intro h
    obtain ⟨hsurj, hker⟩ := h
    refine ⟨?_, ?_⟩
    ·
      intro z w hzw
      have hker_lift : ∀ z : Module.DirectLimit G f, lift R ι G f g Hg z = 0 → z = 0 := by
        intro z hz
        obtain ⟨i, xi, rfl⟩ := exists_of z
        rw [lift_of] at hz
        obtain ⟨j, hij, hfij⟩ := hker i xi hz
        rw [show of R ι G f i xi = of R ι G f j (f i j hij xi) from of_f.symm, hfij, map_zero]
      have hsub : lift R ι G f g Hg (z - w) = 0 := by rw [map_sub, hzw, sub_self]
      have hzw0 := hker_lift (z - w) hsub
      rwa [sub_eq_zero] at hzw0
    ·
      intro x
      obtain ⟨i, xi, hxi⟩ := hsurj x
      exact ⟨of R ι G f i xi, by rw [lift_of, hxi]⟩


lemma DirectLimitCharacterization.directLimit_lift_bijective_iff
  [Ring R] [AddCommGroup L] [Module R L]
  [Preorder ι] [DecidableEq ι] [Nonempty ι] [IsDirectedOrder ι]
  {G : ι → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module R (G i)]
  {f : ∀ i j, i ≤ j → G i →ₗ[R] G j} [DirectedSystem G fun i j h => f i j h]
  (g : ∀ i, G i →ₗ[R] L)
  (Hg : ∀ i j hij x, g j (f i j hij x) = g i x) :
  Function.Bijective (lift R ι G f g Hg) ↔ ((∀ x : L, ∃ i, ∃ xᵢ : G i, g i xᵢ = x) ∧ (∀ i (xᵢ : G i), g i xᵢ = 0 → ∃ j, ∃ hij : i ≤ j, f i j hij xᵢ = 0)) :=
  main g Hg


-- created on 2026-10-23
-- updated on 2026-12-05
