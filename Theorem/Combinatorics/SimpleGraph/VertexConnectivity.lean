/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/VertexConnectivity.lean -/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Def.Combinatorics.SimpleGraph.VertexConnectivity

/-!
# Vertex connectivity

A shared vertex-connectivity predicate for finite simple graphs.
-/

public section


namespace SimpleGraph

/-- A finite graph is 2-vertex-connected exactly when it has at least three vertices, is
connected, and stays connected after deleting each single vertex. -/
theorem isVertexConnected_two_iff {V : Type*} [Fintype V] {G : SimpleGraph V} :
    G.IsVertexConnected 2 ↔
      2 < Fintype.card V ∧ G.Connected ∧
        ∀ v, (G.induce (↑({v} : Finset V) : Set V)ᶜ).Connected := by
  classical
  constructor
  · intro hG
    refine ⟨hG.1, ?_, fun v => hG.2 {v} (by simp)⟩
    have h := hG.2 ∅ (by simp)
    rw [show (↑(∅ : Finset V) : Set V)ᶜ = Set.univ by simp] at h
    exact G.induceUnivIso.connected_iff.mp h
  · rintro ⟨hcard, hconn, hdelete⟩
    refine ⟨hcard, fun S hS ↦ ?_⟩
    have hcardS : S.card = 0 ∨ S.card = 1 := by omega
    rcases hcardS with hzero | hone
    · rw [Finset.card_eq_zero.mp hzero]
      have hs : (↑(∅ : Finset V) : Set V)ᶜ = Set.univ := by simp
      rw [hs]
      exact G.induceUnivIso.connected_iff.mpr hconn
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hone
      exact hdelete v

end SimpleGraph
