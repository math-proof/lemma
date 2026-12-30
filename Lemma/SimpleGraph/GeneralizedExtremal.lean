module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.Combinatorics.SimpleGraph.GeneralizedExtremal
open SimpleGraph
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[generalizedExtremalNumber_eq_sup](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/GeneralizedExtremal.lean)
-/
@[path]
private lemma main
  [Fintype α]
  {n : ℕ}
  {T : SimpleGraph α}
  {H : SimpleGraph β} :
-- imply
  generalizedExtremalNumber n T H =
    Finset.sup (Finset.univ.filter (fun G : SimpleGraph (Fin n) => H.Free G))
    (fun G => G.copyCount T) := by
-- proof
  classical
  unfold generalizedExtremalNumber
  rfl


/--
[generalizedExtremalNumber_eq_sup](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/GeneralizedExtremal.lean)
-/
public abbrev SimpleGraph.generalizedExtremalNumber_eq_sup := @_root_.main


/--
[copyCount_le_generalizedExtremalNumber](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/GeneralizedExtremal.lean)
-/
@[path]
private lemma copyCount_le_generalizedExtremalNumber_path
  [Fintype α]
  {n : ℕ}
  {T : SimpleGraph α}
  {H : SimpleGraph β}
  {G : SimpleGraph (Fin n)}
-- given
  (hG : H.Free G) :
-- imply
  G.copyCount T ≤ generalizedExtremalNumber n T H := by
-- proof
  classical
  unfold generalizedExtremalNumber
  apply Finset.le_sup (s := Finset.univ.filter (fun G : SimpleGraph (Fin n) => H.Free G))
    (f := fun G => G.copyCount T) (b := G)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG⟩


/--
[copyCount_le_generalizedExtremalNumber](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/GeneralizedExtremal.lean)
-/
public abbrev SimpleGraph.copyCount_le_generalizedExtremalNumber := @_root_.copyCount_le_generalizedExtremalNumber_path


/--
[generalizedExtremalNumber_le_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/GeneralizedExtremal.lean)
-/
@[path]
private lemma generalizedExtremalNumber_le_iff_path
  [Fintype α]
  {n : ℕ}
  {T : SimpleGraph α}
  {H : SimpleGraph β}
  {m : ℕ} :
-- imply
  generalizedExtremalNumber n T H ≤ m ↔
    ∀ G : SimpleGraph (Fin n), H.Free G → G.copyCount T ≤ m := by
-- proof
  classical
  unfold generalizedExtremalNumber
  rw [Finset.sup_le_iff]
  constructor
  · intro h G hG
    exact h _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG⟩)
  · intro h b hb
    exact h b (Finset.mem_filter.mp hb).2


/--
[generalizedExtremalNumber_le_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/GeneralizedExtremal.lean)
-/
public abbrev SimpleGraph.generalizedExtremalNumber_le_iff := @_root_.generalizedExtremalNumber_le_iff_path


/--
[exists_free_copyCount_eq_generalizedExtremalNumber](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/GeneralizedExtremal.lean)
-/
@[path]
private lemma exists_free_copyCount_eq_generalizedExtremalNumber_path
  [Fintype α]
  {n : ℕ}
  {T : SimpleGraph α}
  {H : SimpleGraph β}
-- given
  (hne : ∃ G : SimpleGraph (Fin n), H.Free G) :
-- imply
  ∃ G : SimpleGraph (Fin n), H.Free G ∧ G.copyCount T = generalizedExtremalNumber n T H := by
-- proof
  classical
  have hne' : (Finset.univ.filter (fun G : SimpleGraph (Fin n) => H.Free G)).Nonempty := by
    obtain ⟨G0, hG0⟩ := hne
    exact ⟨G0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG0⟩⟩
  have hEx : ∃ G ∈ Finset.univ.filter (fun G : SimpleGraph (Fin n) => H.Free G),
    Finset.sup
      (Finset.univ.filter (fun G : SimpleGraph (Fin n) => H.Free G))
      (fun G => G.copyCount T) = G.copyCount T :=
    Finset.exists_mem_eq_sup
      (Finset.univ.filter (fun G : SimpleGraph (Fin n) => H.Free G)) hne'
      (fun G => G.copyCount T)
  obtain ⟨G, hGmem, hEq⟩ := hEx
  have hFree : H.Free G := (Finset.mem_filter.mp hGmem).2
  have hdef := main n T H
  exact ⟨G, hFree, hEq.symm.trans hdef.symm⟩


-- created on 2026-10-20
-- updated on 2026-12-30