module
public import Mathlib
public import Theorem.StatisticalMechanics.Code.Onsager.TrivalentCycles
public import Theorem.StatisticalMechanics.Code.Onsager.TurningTelescope.Part3
public import Theorem.StatisticalMechanics.Code.Onsager.Torus
public import Theorem.StatisticalMechanics.Code.Onsager.TorusDecoration.Part8


@[expose] public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Onsager/TorusDecoration.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.Onsager

open Finset SimpleGraph

open StatMech.Ising

def ons_portBit {L : ℕ} (F : Finset (Sym2 (ZMod L × ZMod L)))
    (d : ons_Dart L) : Fin 2 :=
  if ons_portEdge L d ∈ F then 1 else 0

noncomputable def ons_evenSubgraphPortPattern (L : ℕ) [Fact (2 < L)]
    (F : Finset (Sym2 (ZMod L × ZMod L)))
    (hF : F ∈ evenSubgraphs (onsTorusGraph L)) : ons_PortPattern L where
  bit := ons_portBit F
  rev_bit := by
    intro d
    simp only [ons_portBit, ons_portEdge_rev]
  site_even := by
    intro v
    have hdata := hF
    rw [evenSubgraphs, Finset.mem_filter, Finset.mem_powerset] at hdata
    have hFeq : F = (onsTorusGraph L).edgeFinset.filter (fun e => e ∈ F) := by
      ext e
      simp only [Finset.mem_filter]
      constructor
      · intro he
        exact ⟨hdata.1 he, he⟩
      · exact And.right
    have hcast : ((incCount F v : ℕ) : ZMod 2) = 0 := by
      apply (CharP.cast_eq_zero_iff (ZMod 2) 2 _).mpr
      exact even_iff_two_dvd.mp (hdata.2 v)
    have hsum := ons_cast_incCount_filter_eq_neighbor_sum
      (onsTorusGraph L) (fun e => e ∈ F) v
    rw [← hFeq, hcast] at hsum
    rw [ons_torus_neighbor_sum_eq_direction_sum] at hsum
    simp only [ons_portBit, ons_portEdge]
    rw [Fin.sum_univ_four] at hsum
    have hz :
        ((if s(v, ons_dirStep L 0 v) ∈ F then (1 : ZMod 2) else 0) +
          (if s(v, ons_dirStep L 1 v) ∈ F then (1 : ZMod 2) else 0) +
          (if s(v, ons_dirStep L 2 v) ∈ F then (1 : ZMod 2) else 0) +
          (if s(v, ons_dirStep L 3 v) ∈ F then (1 : ZMod 2) else 0)) = 0 := by
      simpa only [add_assoc] using hsum.symm
    let a : Fin 2 := if s(v, ons_dirStep L 0 v) ∈ F then 1 else 0
    let b : Fin 2 := if s(v, ons_dirStep L 1 v) ∈ F then 1 else 0
    let c : Fin 2 := if s(v, ons_dirStep L 2 v) ∈ F then 1 else 0
    let d : Fin 2 := if s(v, ons_dirStep L 3 v) ∈ F then 1 else 0
    have hz' : (a : ZMod 2) + b + c + d = 0 := by
      simp [a, b, c, d]
      exact hz
    have fin2_zmod_add (x y : Fin 2) :
        ((x + y : Fin 2) : ZMod 2) = (x : ZMod 2) + (y : ZMod 2) := by
      fin_cases x <;> fin_cases y <;> decide
    have hcast :
        ((a + b + c + d : Fin 2) : ZMod 2) =
          (a : ZMod 2) + b + c + d := by
      rw [fin2_zmod_add, fin2_zmod_add, fin2_zmod_add]
    have hinj : Function.Injective (fun x : Fin 2 => (x : ZMod 2)) := by
      intro x y hxy
      fin_cases x <;> fin_cases y <;> first | rfl | cases hxy
    apply hinj
    change ((a + b + c + d : Fin 2) : ZMod 2) = ((0 : Fin 2) : ZMod 2)
    rw [hcast, hz']

def ons_decoratedPortBit {L : ℕ}
    (D : Finset (Sym2 (ons_Dart L))) (d : ons_Dart L) : Fin 2 :=
  if s(d, ons_dartRev L d) ∈ D then 1 else 0

def ons_decoratedChainBits {L : ℕ}
    (D : Finset (Sym2 (ons_Dart L))) (s : ZMod L × ZMod L) :
    Fin 3 → Fin 2 :=
  ![if s((s, 0), (s, 1)) ∈ D then 1 else 0,
    if s((s, 1), (s, 2)) ∈ D then 1 else 0,
    if s((s, 2), (s, 3)) ∈ D then 1 else 0]

end StatMech.Onsager
