module
public import Initialize.Tactic.Attr.Basic
public import Class.v1.Atlas.Buildings.code.AffineCoxeter.TitsConeFiniteParabolic
open Finset CoxeterGroup TitsCone


/--
[face_subset_nuFinite](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/AffineCoxeter/TitsConeFiniteParabolic.lean)
-/
@[path]
private lemma main
  [DecidableEq B]
  [Fintype B]
  {M : CoxeterMatrix B} [RootSystemData M]
  {I : Finset B}
  {x : B → ℝ}
-- given
  (h₀ : I ≠ Finset.univ)
  (h₁ : x ∈ titsFaceDual M I) :
-- imply
  nuFiniteAt (RootSystemData.Φpos (M := M)) x := by
-- proof
  unfold nuFiniteAt nonposRoots
  apply Set.Finite.subset (RootSystemData.roots_in_subspan_finite (M := M) I h₀)
  intro α ⟨h₂, h₃⟩
  refine ⟨h₂, ?_⟩
  intro s hs
  by_contra h₄
  have h₅ := RootSystemData.pos_pairing_outside_span I x h₁ α h₂ ⟨s, hs, h₄⟩
  linarith


-- created on 2026-10-24
-- updated on 2026-12-30
