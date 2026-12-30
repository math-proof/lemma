module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Theorem.Combinatorics.EndpointMapMultigraph
open EndpointMapMultigraph
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[incident_swap](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/EndpointMapMultigraph.lean)
-/
@[path]
private lemma main
  {end₁ end₂ : E → V}
  {v : V}
  {F : Finset E} :
-- imply
  incident end₂ end₁ v F = incident end₁ end₂ v F := by
-- proof
  classical
  ext e
  simp [or_comm]


/--
[incident_swap](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/EndpointMapMultigraph.lean)
-/
public abbrev EndpointMapMultigraph.incident_swap := @_root_.main


/--
[degreeWithin_swap](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/EndpointMapMultigraph.lean)
-/
@[path]
private lemma degreeWithin_swap_path
  {end₁ end₂ : E → V}
  {F : Finset E}
  {v : V} :
-- imply
  degreeWithin end₂ end₁ F v = degreeWithin end₁ end₂ F v := by
-- proof
  classical
  simp [degreeWithin, Nat.add_comm]
@[simp] theorem mem_support {V E : Type*} (end₁ end₂ : E → V) (F : Finset E) (v : V) :
  v ∈ support end₁ end₂ F ↔ ∃ e ∈ F, end₁ e = v ∨ end₂ e = v := by
  classical
  simp [support]


/--
[degreeWithin_swap](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/EndpointMapMultigraph.lean)
-/
public abbrev EndpointMapMultigraph.degreeWithin_swap := @_root_.degreeWithin_swap_path


/--
[support_swap](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/EndpointMapMultigraph.lean)
-/
@[path]
private lemma support_swap_path
  {end₁ end₂ : E → V}
  {F : Finset E} :
-- imply
  support end₂ end₁ F = support end₁ end₂ F := by
-- proof
  ext v
  simp [or_comm]


/--
[support_swap](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/EndpointMapMultigraph.lean)
-/
public abbrev EndpointMapMultigraph.support_swap := @_root_.support_swap_path


/--
[adjacentUsing_symm](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/EndpointMapMultigraph.lean)
-/
@[path]
private lemma adjacentUsing_symm_path
  {end₁ end₂ : E → V}
  {F : Finset E}
  {u v : V} :
-- imply
  AdjacentUsing end₁ end₂ F u v ↔ AdjacentUsing end₁ end₂ F v u := by
-- proof
  classical
  simp [AdjacentUsing, and_comm, or_comm]


/--
[adjacentUsing_symm](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/EndpointMapMultigraph.lean)
-/
public abbrev EndpointMapMultigraph.adjacentUsing_symm := @_root_.adjacentUsing_symm_path


/--
[adjacentUsing_swap](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/EndpointMapMultigraph.lean)
-/
@[path]
private lemma adjacentUsing_swap_path
  {end₁ end₂ : E → V}
  {F : Finset E}
  {u v : V} :
-- imply
  AdjacentUsing end₂ end₁ F u v ↔ AdjacentUsing end₁ end₂ F u v := by
-- proof
  classical
  simp [AdjacentUsing, and_comm, or_comm]


/--
[adjacentUsing_swap](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/EndpointMapMultigraph.lean)
-/
public abbrev EndpointMapMultigraph.adjacentUsing_swap := @_root_.adjacentUsing_swap_path


/--
[isConnectedOnSupport_swap](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/EndpointMapMultigraph.lean)
-/
@[path]
private lemma isConnectedOnSupport_swap_path
  {end₁ end₂ : E → V}
  {F : Finset E} :
-- imply
  IsConnectedOnSupport end₂ end₁ F ↔ IsConnectedOnSupport end₁ end₂ F := by
-- proof
  have hadj : AdjacentUsing end₂ end₁ F = AdjacentUsing end₁ end₂ F := by
    funext u v
    exact propext (adjacentUsing_swap_path end₁ end₂ F u v)
  rw [IsConnectedOnSupport, IsConnectedOnSupport, support_swap_path, hadj]


/--
[isConnectedOnSupport_swap](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/EndpointMapMultigraph.lean)
-/
public abbrev EndpointMapMultigraph.isConnectedOnSupport_swap := @_root_.isConnectedOnSupport_swap_path


/--
[isCircuit_swap](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/EndpointMapMultigraph.lean)
-/
@[path]
private lemma isCircuit_swap_path
  {end₁ end₂ : E → V}
  {F : Finset E} :
-- imply
  IsCircuit end₂ end₁ F ↔ IsCircuit end₁ end₂ F := by
-- proof
  simp only [IsCircuit, support_swap_path, degreeWithin_swap_path, isConnectedOnSupport_swap_path]


/--
[isCircuit_swap](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/EndpointMapMultigraph.lean)
-/
public abbrev EndpointMapMultigraph.isCircuit_swap := @_root_.isCircuit_swap_path


/--
[degreeWithin_eq_card_incident_of_loopless](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/EndpointMapMultigraph.lean)
-/
@[path]
private lemma degreeWithin_eq_card_incident_of_loopless_path
  {end₁ end₂ : E → V}
  {F : Finset E}
  {v : V}
-- given
  (h : ∀ e ∈ F, end₁ e ≠ end₂ e) :
-- imply
  degreeWithin end₁ end₂ F v = (incident end₁ end₂ v F).card := by
-- proof
  classical
  let F₁ := F.filter (fun e => end₁ e = v)
  let F₂ := F.filter (fun e => end₂ e = v)
  have hdisjoint : Disjoint F₁ F₂ := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    simp only [F₁, F₂, Finset.mem_filter] at he₁ he₂
    exact h e he₁.1 (he₁.2.trans he₂.2.symm)
  have hunion : F₁ ∪ F₂ = incident end₁ end₂ v F := by
    ext e
    simp only [F₁, F₂, incident, Finset.mem_union, Finset.mem_filter]
    tauto
  rw [degreeWithin]
  change F₁.card + F₂.card = _
  rw [← Finset.card_union_of_disjoint hdisjoint, hunion]
@[simp] theorem mem_cut {V E : Type*} [Fintype E] (end₁ end₂ : E → V)
  (X : Finset V) (e : E) :
  e ∈ cut end₁ end₂ X ↔ (end₁ e ∈ X) ≠ (end₂ e ∈ X) := by
  classical
  simp [cut]


/--
[degreeWithin_eq_card_incident_of_loopless](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/EndpointMapMultigraph.lean)
-/
public abbrev EndpointMapMultigraph.degreeWithin_eq_card_incident_of_loopless := @_root_.degreeWithin_eq_card_incident_of_loopless_path


/--
[cut_swap](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/EndpointMapMultigraph.lean)
-/
@[path]
private lemma cut_swap_path
  [Fintype E]
  {end₁ end₂ : E → V}
  {X : Finset V} :
-- imply
  cut end₂ end₁ X = cut end₁ end₂ X := by
-- proof
  ext e
  simp only [mem_cut]
  exact ne_comm


/--
[cut_swap](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/EndpointMapMultigraph.lean)
-/
public abbrev EndpointMapMultigraph.cut_swap := @_root_.cut_swap_path


/--
[degreeWithin_singleton_loop](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/EndpointMapMultigraph.lean)
-/
@[path]
private lemma degreeWithin_singleton_loop_path
  {end₁ end₂ : E → V}
  {e : E}
-- given
  (h : end₁ e = end₂ e) :
-- imply
  degreeWithin end₁ end₂ {e} (end₁ e) = 2 := by
-- proof
  classical
  rw [degreeWithin, Finset.filter_singleton, Finset.filter_singleton]
  simp [h.symm]


/--
[degreeWithin_singleton_loop](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/EndpointMapMultigraph.lean)
-/
public abbrev EndpointMapMultigraph.degreeWithin_singleton_loop := @_root_.degreeWithin_singleton_loop_path


/--
[loop_not_mem_cut](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/EndpointMapMultigraph.lean)
-/
@[path]
private lemma loop_not_mem_cut_path
  [Fintype E]
  {end₁ end₂ : E → V}
  {X : Finset V}
  {e : E}
-- given
  (h : end₁ e = end₂ e) :
-- imply
  e ∉ cut end₁ end₂ X := by
-- proof
  classical
  simp [h]
@[simp] theorem isConnectedOnSupport_empty {V E : Type*} (end₁ end₂ : E → V) :
  IsConnectedOnSupport end₁ end₂ (∅ : Finset E) := by
  simp [IsConnectedOnSupport]
@[simp] theorem not_isCircuit_empty {V E : Type*} (end₁ end₂ : E → V) :
  ¬IsCircuit end₁ end₂ (∅ : Finset E) := by
  simp [IsCircuit]


/--
[loop_not_mem_cut](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/EndpointMapMultigraph.lean)
-/
public abbrev EndpointMapMultigraph.loop_not_mem_cut := @_root_.loop_not_mem_cut_path


/--
[mem_incident](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/EndpointMapMultigraph.lean)
-/
@[path]
private lemma mem_incident_eq_path
  {end₁ end₂ : E → V}
  {v : V}
  {F : Finset E}
  {e : E} :
-- imply
  e ∈ incident end₁ end₂ v F ↔ e ∈ F ∧ (end₁ e = v ∨ end₂ e = v) := by
-- proof
  apply EndpointMapMultigraph.mem_incident end₁ end₂ v F e


/--
[mem_incident](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/EndpointMapMultigraph.lean)
-/
public abbrev mem_incident_eq := @_root_.mem_incident_eq_path

/--
[mem_support](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/EndpointMapMultigraph.lean)
-/
@[path]
private lemma mem_support_eq_path
  {end₁ end₂ : E → V}
  {F : Finset E}
  {v : V} :
-- imply
  v ∈ support end₁ end₂ F ↔ ∃ e ∈ F, end₁ e = v ∨ end₂ e = v := by
-- proof
  apply EndpointMapMultigraph.mem_support end₁ end₂ F v


/--
[mem_support](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/EndpointMapMultigraph.lean)
-/
public abbrev mem_support_eq := @_root_.mem_support_eq_path

/--
[mem_cut](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/EndpointMapMultigraph.lean)
-/
@[path]
private lemma mem_cut_eq_path
  [Fintype E]
  {end₁ end₂ : E → V}
  {X : Finset V}
  {e : E} :
-- imply
  e ∈ cut end₁ end₂ X ↔ (end₁ e ∈ X) ≠ (end₂ e ∈ X) := by
-- proof
  apply EndpointMapMultigraph.mem_cut end₁ end₂ X e


/--
[mem_cut](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/EndpointMapMultigraph.lean)
-/
public abbrev mem_cut_eq := @_root_.mem_cut_eq_path

/--
[isConnectedOnSupport_empty](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/EndpointMapMultigraph.lean)
-/
@[path]
private lemma isConnectedOnSupport_empty_eq_path
  {end₁ end₂ : E → V} :
-- imply
  IsConnectedOnSupport end₁ end₂ (∅ : Finset E) := by
-- proof
  apply EndpointMapMultigraph.isConnectedOnSupport_empty end₁ end₂


/--
[isConnectedOnSupport_empty](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/EndpointMapMultigraph.lean)
-/
public abbrev isConnectedOnSupport_empty_eq := @_root_.isConnectedOnSupport_empty_eq_path

/--
[not_isCircuit_empty](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/EndpointMapMultigraph.lean)
-/
@[path]
private lemma not_isCircuit_empty_eq_path
  {end₁ end₂ : E → V} :
-- imply
  ¬IsCircuit end₁ end₂ (∅ : Finset E) := by
-- proof
  apply EndpointMapMultigraph.not_isCircuit_empty end₁ end₂


-- created on 2026-10-20
-- updated on 2026-12-30