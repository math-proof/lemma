module
import all Def.Combinatorics.SimpleGraph.FleischnerStrong.Part15
import all Def.Combinatorics.SimpleGraph.FleischnerStrong.Part16
import all Def.Combinatorics.SimpleGraph.FleischnerStrong.Part21
import all Def.Combinatorics.SimpleGraph.FleischnerStrong.Part24
import all Def.Combinatorics.SimpleGraph.FleischnerStrong.Part27
import all Def.Combinatorics.SimpleGraph.FleischnerStrong.Part29
public import Def.Combinatorics.SimpleGraph.StrongSquareCycle
public import Lemma.SimpleGraph.StrongSquareCycle
public import Lemma.SimpleGraph.VertexConnectivity
public import Theorem.SimpleGraph.Contraction
public import Theorem.SimpleGraph.EdgeIndexedMultigraph
public import Theorem.SimpleGraph.Riha
public import Theorem.Combinatorics.SimpleGraph.VertexConnectivity
public import Theorem.Combinatorics.SimpleGraph.Contraction.Part3
public import Def.Combinatorics.SimpleGraph.EdgeIndexedMultigraph.Part4
public import Def.Combinatorics.SimpleGraph.Riha
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Data.List.ChainOfFn
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.NodupEquivFin
public import Mathlib.Data.ZMod.Basic
public import Def.Combinatorics.SimpleGraph.FleischnerStrong.Part29
public section


/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/FleischnerStrong.lean -/
/-
Authors: Adam Kiezun, Muse Spark 1.3, Codex
-/
/-!
# The strengthened Fleischner theorem

This file proves the vertex-rooted form of Fleischner's theorem: the square has a Hamiltonian
cycle whose two edges at a prescribed vertex are edges of the original graph.

The proof-specific component, trail, transition, Euler-circuit, and marking constructions are
private to this module.
-/
/-! ## CycleComplement -/
namespace SimpleGraph

private theorem reachable_of_adj_or_skip {G : SimpleGraph V}
    (v : ℕ → V) (m : ℕ) (selected : ℕ → Prop)
    (hterminal : ¬selected m)
    (hadj : ∀ i, i < m → ¬selected (i + 1) → G.Adj (v i) (v (i + 1)))
    (hskip : ∀ i, i + 2 ≤ m → selected (i + 1) → G.Adj (v i) (v (i + 2))) :
    ∀ i, i ≤ m → G.Reachable (v i) (v m) := by
  classical
  intro i hi
  have hbase : ∀ j, m ≤ j → j ≤ m → G.Reachable (v j) (v m) := by
    intro j hmj hjm
    have hj : j = m := by omega
    subst j
    exact ⟨Walk.nil⟩
  have hstep : ∀ k (hk : k < m),
      (∀ j, k + 1 ≤ j → j ≤ m → G.Reachable (v j) (v m)) →
        ∀ j, k ≤ j → j ≤ m → G.Reachable (v j) (v m) := by
    intro k hk ih j hkj hjm
    by_cases hjk : j = k
    · subst j
      by_cases hs : selected (k + 1)
      · have hk2 : k + 2 ≤ m := by
          by_contra h
          have hkm : k + 1 = m := by omega
          exact hterminal (hkm ▸ hs)
        exact (hskip k hk2 hs).reachable.trans (ih (k + 2) (by omega) hk2)
      · exact (hadj k hk hs).reachable.trans
          (ih (k + 1) (by omega) (by omega))
    · exact ih j (by omega) hjm
  exact Nat.decreasingInduction (motive := fun k hk ↦
    ∀ j, k ≤ j → j ≤ m → G.Reachable (v j) (v m)) hstep hbase hi i (le_refl i) hi

namespace Walk

private theorem augmentedTrailMultigraph_ends_original {G : SimpleGraph V} {x : V} (c : G.Walk x x)
    (cover : (D : c.outsideGraph.ConnectedComponent) → c.ComponentTrailCover D)
    [NeZero c.length] {d : Fin c.length → ℕ} (q : CyclicParityCompletion d)
    (i : Fin c.length) :
    (c.augmentedTrailMultigraph cover q).ends
        (c.augmentedOriginalEdge cover q i) =
      s(c.getVert i, c.getVert (i + 1)) :=
  rfl

private theorem ActiveCycleCopy.ne_zero {n : ℕ} [NeZero n]
    {d : Fin n → ℕ} (q : CyclicParityCompletion d) (i : ActiveCycleCopy q) :
    i.1 ≠ 0 := by
  intro hi
  have hone := i.2
  rw [hi, q.copies_zero] at hone
  omega

private theorem ActiveCycleCopy.ne_of_copies_eq_zero {n : ℕ} [NeZero n]
    {d : Fin n → ℕ} (q : CyclicParityCompletion d) (i : ActiveCycleCopy q)
    (j : Fin n) (hj : q.copies j = 0) : i.1 ≠ j := by
  intro hij
  subst j
  omega

private theorem ActiveCycleCopy.val_add_one_lt {n : ℕ} [NeZero n]
    {d : Fin n → ℕ} (q : CyclicParityCompletion d) (i : ActiveCycleCopy q)
    (hlast : q.copies (cycleLastIndex n) = 0) : i.1.val + 1 < n := by
  have hn : 0 < n := NeZero.pos n
  have hilast : i.1 ≠ cycleLastIndex n :=
    i.ne_of_copies_eq_zero q _ hlast
  have hilastval : i.1.val ≠ n - 1 := by
    intro h
    apply hilast
    apply Fin.ext
    exact h
  have hi := i.1.isLt
  omega

private theorem split_original_not_paired {G : SimpleGraph V} {x : V} (c : G.Walk x x) (hc : c.IsCycle)
    (cover : (D : c.outsideGraph.ConnectedComponent) → c.ComponentTrailCover D)
    [NeZero c.length] {d : Fin c.length → ℕ} (q : CyclicParityCompletion d)
    (k : Fin c.length) (hlast : q.copies (cycleLastIndex c.length) = 0)
    (j : Fin c.length)
    (hj : ∀ i : ActiveCycleCopy q, splitPartnerIndex k i.1 ≠ j) :
    c.augmentedOriginalEdge cover q j ∉ Set.range
      ((c.augmentedTrailMultigraph cover q).transitionEdge
        (c.splitCycleTransition hc cover q k hlast)) := by
  have hleft (u : ActiveCycleCopy q) :
      (c.splitCycleTransition hc cover q k hlast u).left =
        c.augmentedOriginalEdge cover q (splitPartnerIndex k u.1) := by
    by_cases h : u.1.val < k.val <;> simp [splitCycleTransition, h]
  have hright (u : ActiveCycleCopy q) :
      (c.splitCycleTransition hc cover q k hlast u).right =
        c.augmentedCopiedEdge cover q u.2 := by
    by_cases h : u.1.val < k.val <;> simp [splitCycleTransition, h]
  rintro ⟨⟨i, side⟩, he⟩
  have hside : side = 0 ∨ side = 1 := by
    have hval : side.val = 0 ∨ side.val = 1 := by omega
    exact hval.imp Fin.ext Fin.ext
  rcases hside with rfl | rfl
  · apply hj i
    simpa [EdgeIndexedMultigraph.transitionEdge, hleft, augmentedOriginalEdge] using he
  · simp [EdgeIndexedMultigraph.transitionEdge, hright, augmentedOriginalEdge,
      augmentedCopiedEdge] at he

private theorem split_compressed_adj_original {G : SimpleGraph V} {x : V} (c : G.Walk x x) (hc : c.IsCycle)
    (cover : (D : c.outsideGraph.ConnectedComponent) → c.ComponentTrailCover D)
    [NeZero c.length] {d : Fin c.length → ℕ} (q : CyclicParityCompletion d)
    (k : Fin c.length) (hlast : q.copies (cycleLastIndex c.length) = 0)
    (j : Fin c.length)
    (hj : ∀ i : ActiveCycleCopy q, splitPartnerIndex k i.1 ≠ j) :
    (c.splitCompressedMultigraph hc cover q k hlast).underlying.Adj
      (c.getVert j) (c.getVert (j + 1)) := by
  apply (c.splitCompressedMultigraph hc cover q k hlast).underlying_adj.mpr
  exact ⟨Sum.inl ⟨c.augmentedOriginalEdge cover q j,
    c.split_original_not_paired hc cover q k hlast j hj⟩,
    c.augmentedTrailMultigraph_ends_original cover q j⟩

private theorem split_compressed_adj_forward_skip {G : SimpleGraph V} {x : V} (c : G.Walk x x) (hc : c.IsCycle)
    (cover : (D : c.outsideGraph.ConnectedComponent) → c.ComponentTrailCover D)
    [NeZero c.length] {d : Fin c.length → ℕ} (q : CyclicParityCompletion d)
    (k : Fin c.length) (hlast : q.copies (cycleLastIndex c.length) = 0)
    (i : ActiveCycleCopy q) (hi : i.1.val < k.val) :
    (c.splitCompressedMultigraph hc cover q k hlast).underlying.Adj
      (c.getVert (i.1.val - 1)) (c.getVert (i.1.val + 1)) := by
  apply (c.splitCompressedMultigraph hc cover q k hlast).underlying_adj.mpr
  refine ⟨Sum.inr i, ?_⟩
  change s((c.splitCycleTransition hc cover q k hlast i).before,
    (c.splitCycleTransition hc cover q k hlast i).after) = _
  simp [splitCycleTransition, hi]

private theorem split_compressed_adj_reverse_skip {G : SimpleGraph V} {x : V} (c : G.Walk x x) (hc : c.IsCycle)
    (cover : (D : c.outsideGraph.ConnectedComponent) → c.ComponentTrailCover D)
    [NeZero c.length] {d : Fin c.length → ℕ} (q : CyclicParityCompletion d)
    (k : Fin c.length) (hlast : q.copies (cycleLastIndex c.length) = 0)
    (i : ActiveCycleCopy q) (hi : ¬i.1.val < k.val) :
    (c.splitCompressedMultigraph hc cover q k hlast).underlying.Adj
      (c.getVert (i.1.val + 2)) (c.getVert i.1.val) := by
  apply (c.splitCompressedMultigraph hc cover q k hlast).underlying_adj.mpr
  refine ⟨Sum.inr i, ?_⟩
  change s((c.splitCycleTransition hc cover q k hlast i).before,
    (c.splitCycleTransition hc cover q k hlast i).after) = _
  simp [splitCycleTransition, hi]

theorem split_partner_ne_forward_original {n : ℕ} [NeZero n]
    {d : Fin n → ℕ} (q : CyclicParityCompletion d) (k j : Fin n)
    (hlast : q.copies (cycleLastIndex n) = 0) (hjk : j.val < k.val)
    (hzero : ∀ h : j.val + 1 < k.val,
      q.copies ⟨j.val + 1, lt_trans h k.isLt⟩ = 0)
    (i : ActiveCycleCopy q) : splitPartnerIndex k i.1 ≠ j := by
  intro heq
  have hval := congrArg Fin.val heq
  rw [splitPartnerIndex_val_on_active q k hlast i] at hval
  have hipos : 0 < i.1.val :=
    Nat.pos_of_ne_zero (fun h ↦ i.ne_zero q (Fin.ext h))
  by_cases hik : i.1.val < k.val
  · simp [hik] at hval
    have hjnext : j.val + 1 < k.val := by omega
    have hinext : i.1 = ⟨j.val + 1, lt_trans hjnext k.isLt⟩ := by
      apply Fin.ext
      change i.1.val = j.val + 1
      omega
    have hone := i.2
    rw [hinext, hzero hjnext] at hone
    omega
  · simp [hik] at hval
    omega

theorem split_partner_ne_reverse_original {n : ℕ} [NeZero n]
    {d : Fin n → ℕ} (q : CyclicParityCompletion d) (k j : Fin n)
    (hlast : q.copies (cycleLastIndex n) = 0) (hkj : k.val ≤ j.val)
    (hzero : k.val < j.val →
      q.copies ⟨j.val - 1, by omega⟩ = 0)
    (i : ActiveCycleCopy q) : splitPartnerIndex k i.1 ≠ j := by
  intro heq
  have hval := congrArg Fin.val heq
  rw [splitPartnerIndex_val_on_active q k hlast i] at hval
  have hipos : 0 < i.1.val :=
    Nat.pos_of_ne_zero (fun h ↦ i.ne_zero q (Fin.ext h))
  by_cases hik : i.1.val < k.val
  · simp [hik] at hval
    omega
  · simp [hik] at hval
    have hiend := i.val_add_one_lt q hlast
    by_cases hkj' : k.val = j.val
    · omega
    · have hkjlt : k.val < j.val := by omega
      have hiprev : i.1 = ⟨j.val - 1, by omega⟩ := by
        apply Fin.ext
        change i.1.val = j.val - 1
        omega
      have hone := i.2
      rw [hiprev, hzero hkjlt] at hone
      omega

theorem split_forward_reachable_root {G : SimpleGraph V} {x : V} (c : G.Walk x x) (hc : c.IsCycle)
    (cover : (D : c.outsideGraph.ConnectedComponent) → c.ComponentTrailCover D)
    [NeZero c.length] {d : Fin c.length → ℕ} (q : CyclicParityCompletion d)
    (k : Fin c.length) (hlast : q.copies (cycleLastIndex c.length) = 0)
    (r : ℕ) (hr : r ≤ k.val) :
    (c.splitCompressedMultigraph hc cover q k hlast).underlying.Reachable
      (c.getVert r) x := by
  let selected : ℕ → Prop := fun t ↦
    ∃ ht : t < c.length, t < k.val ∧ q.copies ⟨t, ht⟩ = 1
  have hterminal : ¬selected k.val := by
    rintro ⟨hklen, hkk, hcopy⟩
    omega
  have hadj : ∀ i, i < k.val → ¬selected (i + 1) →
      (c.splitCompressedMultigraph hc cover q k hlast).underlying.Adj
        (c.getVert i) (c.getVert (i + 1)) := by
    intro i hik hnsel
    let j : Fin c.length := ⟨i, lt_trans hik k.isLt⟩
    apply c.split_compressed_adj_original hc cover q k hlast j
    apply split_partner_ne_forward_original q k j hlast
    · exact hik
    · intro hinext
      have hcopy : q.copies
          ⟨j.val + 1, lt_trans hinext k.isLt⟩ = 0 := by
        by_contra hzero
        have hone : q.copies ⟨j.val + 1, lt_trans hinext k.isLt⟩ = 1 := by
          have hlt := q.copies_lt_two ⟨j.val + 1, lt_trans hinext k.isLt⟩
          omega
        apply hnsel
        exact ⟨lt_trans hinext k.isLt, hinext, hone⟩
      exact hcopy
  have hskip : ∀ i, i + 2 ≤ k.val → selected (i + 1) →
      (c.splitCompressedMultigraph hc cover q k hlast).underlying.Adj
        (c.getVert i) (c.getVert (i + 2)) := by
    rintro i hi2 ⟨hi1len, hi1k, hcopy⟩
    let a : ActiveCycleCopy q := ⟨⟨i + 1, hi1len⟩, hcopy⟩
    have h := c.split_compressed_adj_forward_skip hc cover q k hlast a hi1k
    simpa [a] using h
  have hpath := reachable_of_adj_or_skip
    (G := (c.splitCompressedMultigraph hc cover q k hlast).underlying)
    (fun i ↦ c.getVert i) k.val selected hterminal hadj hskip
  have hroot := hpath 0 (Nat.zero_le k.val)
  exact (hpath r hr).trans (by simpa using hroot.symm)

theorem split_reverse_reachable_root {G : SimpleGraph V} {x : V} (c : G.Walk x x) (hc : c.IsCycle)
    (cover : (D : c.outsideGraph.ConnectedComponent) → c.ComponentTrailCover D)
    [NeZero c.length] {d : Fin c.length → ℕ} (q : CyclicParityCompletion d)
    (k : Fin c.length) (hlast : q.copies (cycleLastIndex c.length) = 0)
    (r : ℕ) (hkr : k.val ≤ r) (hrn : r < c.length) :
    (c.splitCompressedMultigraph hc cover q k hlast).underlying.Reachable
      (c.getVert r) x := by
  let m := c.length - k.val
  let selected : ℕ → Prop := fun t ↦
    ∃ i : ActiveCycleCopy q, ¬i.1.val < k.val ∧ i.1.val + t + 1 = c.length
  have hterminal : ¬selected m := by
    rintro ⟨i, hik, hi⟩
    dsimp [m] at hi
    omega
  have hadj : ∀ a, a < m → ¬selected (a + 1) →
      (c.splitCompressedMultigraph hc cover q k hlast).underlying.Adj
        (c.getVert (c.length - a)) (c.getVert (c.length - (a + 1))) := by
    intro a ham hnsel
    let j : Fin c.length := ⟨c.length - a - 1, by
      have hn := NeZero.pos c.length
      dsimp [m] at ham
      omega⟩
    have hkj : k.val ≤ j.val := by
      dsimp [j, m] at ham ⊢
      omega
    have hnotpaired : ∀ i : ActiveCycleCopy q, splitPartnerIndex k i.1 ≠ j := by
      apply split_partner_ne_reverse_original q k j hlast hkj
      intro hkjlt
      by_contra hzero
      have hone : q.copies ⟨j.val - 1, by omega⟩ = 1 := by
        have hlt := q.copies_lt_two ⟨j.val - 1, by omega⟩
        omega
      let i : ActiveCycleCopy q := ⟨⟨j.val - 1, by omega⟩, hone⟩
      apply hnsel
      refine ⟨i, ?_, ?_⟩
      · dsimp [i]
        omega
      · change (j.val - 1) + (a + 1) + 1 = c.length
        have hjval : j.val = c.length - a - 1 := rfl
        omega
    have horig := c.split_compressed_adj_original hc cover q k hlast j hnotpaired
    have hsucc : c.getVert (j + 1) = c.getVert (c.length - a) := by
      congr 1
      dsimp [j, m] at ham ⊢
      omega
    rw [hsucc] at horig
    exact horig.symm
  have hskip : ∀ a, a + 2 ≤ m → selected (a + 1) →
      (c.splitCompressedMultigraph hc cover q k hlast).underlying.Adj
        (c.getVert (c.length - a)) (c.getVert (c.length - (a + 2))) := by
    rintro a ha2 ⟨i, hik, hi⟩
    have h := c.split_compressed_adj_reverse_skip hc cover q k hlast i hik
    dsimp [m] at ha2
    convert h using 1 <;> congr 1 <;> omega
  have hpath := reachable_of_adj_or_skip
    (G := (c.splitCompressedMultigraph hc cover q k hlast).underlying)
    (fun t ↦ c.getVert (c.length - t)) m selected hterminal hadj hskip
  have ht : c.length - r ≤ m := by
    dsimp [m]
    omega
  have hroot := hpath 0 (Nat.zero_le m)
  have hrpath := hpath (c.length - r) ht
  simpa [m, Nat.sub_sub_self (Nat.le_of_lt hrn)] using hrpath.trans hroot.symm

end Walk
end SimpleGraph
