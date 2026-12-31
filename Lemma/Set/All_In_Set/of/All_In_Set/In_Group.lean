import Mathlib
import Initialize.Tactic.Attr.Basic
import Theorem.v1.Atlas.Buildings.code.AffineCoxeter.TransitiveAlcovesHelper
open Set AffineReflectionGroup
open scoped InnerProductSpace


/--
[group_maps_chamber_surj](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/AffineCoxeter/TransitiveAlcovesHelper.lean)
-/
@[path]
private lemma group_maps_chamber_surj
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  {W : AffineReflectionGroup E}
  {C D : W.arrangement.Chamber}
  {w : E ≃ᵃⁱ[ℝ] E}
-- given
  (hw : w ∈ W.group)
  (h_maps : ∀ x ∈ C.set, w x ∈ D.set) :
-- imply
  ∀ y : E, y ∈ C.set ↔ w y ∈ D.set := by
-- proof
  have hC_sub : C.set ⊆ (w : E → E) ⁻¹' D.set := fun x hx => h_maps x hx
  have hpreimage_compl : (w : E → E) ⁻¹' D.set ⊆ W.arrangement.complement := by
    intro x hx
    have hwx_compl := D.subset_complement hx
    rw [HyperplaneArrangement.complement] at hwx_compl ⊢
    simp only [Set.mem_diff, Set.mem_univ, true_and] at hwx_compl ⊢
    intro hx_union
    apply hwx_compl
    rw [HyperplaneArrangement.unionSet] at hx_union ⊢
    simp only [Set.mem_iUnion] at hx_union ⊢
    obtain ⟨ξ, hξ_mem, hx_carrier⟩ := hx_union
    obtain ⟨ξ', hξ'_mem, hξ'_char⟩ := W.stable w hw ξ hξ_mem
    exact ⟨ξ', hξ'_mem, (hξ'_char x).mpr hx_carrier⟩
  have hpreimage_conn : IsConnected ((w : E → E) ⁻¹' D.set) := by
    rw [show (w : E → E) ⁻¹' D.set = w.symm '' D.set from by
      ext x; constructor
      · intro hx; exact ⟨w x, hx, w.symm_apply_apply x⟩
      · intro ⟨d, hd, hxd⟩; rw [← hxd]; show w (w.symm d) ∈ D.set; rwa [w.apply_symm_apply]]
    exact D.isConnected.image (w.symm : E → E) w.symm.continuous.continuousOn
  have hpreimage_sub_C : (w : E → E) ⁻¹' D.set ⊆ C.set :=
    C.is_maximal _ hpreimage_compl hpreimage_conn hC_sub
  intro y
  constructor
  · exact fun hy => h_maps y hy
  · exact fun hy => hpreimage_sub_C hy

/--
[gallery_connectivity_axiom](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/AffineCoxeter/TransitiveAlcovesHelper.lean)
-/
@[path]
private lemma gallery_connectivity_axiom
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  {W : AffineReflectionGroup E}
  {C D : W.arrangement.Chamber} :
-- imply
  ∃ (reflections : List (E ≃ᵃⁱ[ℝ] E)), (∀ s ∈ reflections, s * s = 1 ∧ ∃ η ∈ W.arrangement.hyperplanes, ∀ y ∈ η.carrier, s y = y) ∧ (∀ y : E, y ∈ D.set ↔ reflections.prod y ∈ C.set) := by
-- proof
  sorry
private lemma list_prod_mem_group
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  {W : AffineReflectionGroup E}
  {G : Subgroup (E ≃ᵃⁱ[ℝ] E)}
  {l : List (E ≃ᵃⁱ[ℝ] E)}
-- given
  (hl : ∀ s ∈ l, s ∈ G) :
-- imply
  l.prod ∈ G := by
-- proof
  induction l with
  | nil => simp
  | cons s rest ih =>
    simp only [List.prod_cons]
    exact G.mul_mem (hl s List.mem_cons_self)
      (ih (fun t ht => hl t (List.mem_cons_of_mem s ht)))

/--
[involution_fixing_hyperplane_mem_group](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/AffineCoxeter/TransitiveAlcovesHelper.lean)
-/
@[path]
private lemma involution_fixing_hyperplane_mem_group
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  {W : AffineReflectionGroup E}
  {s : E ≃ᵃⁱ[ℝ] E}
  {η : AffineHyperplane E}
-- given
  (hη : η ∈ W.arrangement.hyperplanes)
  (hs_inv : s * s = 1)
  (hs_fix : ∀ y ∈ η.carrier, s y = y) :
-- imply
  s ∈ W.group := by
-- proof
  sorry
private lemma group_transitive_on_alcoves_aux
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  {W : AffineReflectionGroup E}
  {C D : W.Alcove} :
-- imply
  ∃ w ∈ W.group, ∀ y : E, y ∈ D.set ↔ (w : E ≃ᵃⁱ[ℝ] E) y ∈ C.set := by
-- proof
  sorry


-- created on 2026-10-23
-- updated on 2026-12-31
