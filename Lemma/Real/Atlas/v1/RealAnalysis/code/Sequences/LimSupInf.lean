module
public import Syntax.Order.Sup
public import Mathlib
public import Initialize.Tactic.Attr.Basic
open Filter
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[limsup_eq_lim_sup_tail](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/RealAnalysis/code/Sequences/LimSupInf.lean)
-/
@[path]
private lemma main
  {x : ℕ → ℝ}
-- given
  (hb : (sup[i] x i < ∞))
  (hb' : BddBelow (Set.range x)) :
-- imply
  Filter.limsup x Filter.atTop = ⨅ n : ℕ, ⨆ i : ℕ, x (i + n) := by
-- proof
  have hbdd : IsBoundedUnder (· ≤ ·) atTop x := hb.isBoundedUnder_of_range
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop x := by
    rw [IsCoboundedUnder, IsCobounded]
    obtain ⟨c, hc⟩ := hb'
    exact ⟨c, fun a ha => by
      rw [eventually_map, eventually_atTop] at ha
      obtain ⟨N, hN⟩ := ha
      exact le_trans (hc (Set.mem_range_self N)) (hN N le_rfl)⟩
  have hbdd_tail : ∀ n, (sup[i] x (i + n) < ∞) := by
    intro n
    obtain ⟨M, hM⟩ := hb
    exact ⟨M, by intro y ⟨i, hi⟩; rw [← hi]; exact hM (Set.mem_range_self (i + n))⟩
  have hbdd_below_sups : BddBelow (Set.range (fun n => ⨆ i : ℕ, x (i + n))) := by
    obtain ⟨c, hc⟩ := hb'
    exact ⟨c, by
      intro y ⟨n, hn⟩; rw [← hn]
      exact le_trans (hc (Set.mem_range_self (0 + n))) (le_ciSup (hbdd_tail n) 0)⟩
  apply le_antisymm
  ·
    apply le_ciInf
    intro n
    apply limsup_le_of_le hcobdd
    rw [eventually_atTop]
    refine ⟨n, fun m hm => ?_⟩
    calc x m = x ((m - n) + n) := by congr 1; omega
      _ ≤ ⨆ i, x (i + n) := le_ciSup (hbdd_tail n) (m - n)
  ·
    apply le_limsup_of_le hbdd
    intro b hb_ev
    rw [eventually_atTop] at hb_ev
    obtain ⟨N, hN⟩ := hb_ev
    calc ⨅ n, ⨆ i, x (i + n)
      ≤ ⨆ i, x (i + N) := ciInf_le hbdd_below_sups N
      _ ≤ b := ciSup_le (fun i => hN (i + N) (Nat.le_add_left N i))


/--
[limsup_eq_lim_sup_tail](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/RealAnalysis/code/Sequences/LimSupInf.lean)
-/
public abbrev Sequences.limsup_eq_lim_sup_tail := @_root_.main



/--
[convergent_iff_limsup_eq_liminf](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/RealAnalysis/code/Sequences/LimSupInf.lean)
-/
@[path]
private lemma convergent_iff_limsup_eq_liminf_path
  {x : ℕ → ℝ}
-- given
  (hbdd : (sup[i] x i < ∞) ∧ BddBelow (Set.range x)) :
-- imply
  (∃ L, Filter.Tendsto x Filter.atTop (nhds L)) ↔ Filter.limsup x Filter.atTop = Filter.liminf x Filter.atTop := by
-- proof
  constructor
  ·
    rintro ⟨L, hL⟩
    have h1 := hL.limsup_eq
    have h2 := hL.liminf_eq
    linarith
  ·
    intro heq
    exact ⟨Filter.limsup x Filter.atTop,
      tendsto_of_liminf_eq_limsup heq.symm rfl
        (hbdd.1.isBoundedUnder_of_range)
        (hbdd.2.isBoundedUnder_of_range)⟩


-- created on 2026-10-23
-- updated on 2026-12-30