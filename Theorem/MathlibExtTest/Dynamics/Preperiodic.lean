/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExtTest/Dynamics/Preperiodic.lean -/
module

public import Def.Dynamics.Preperiodic.Part2
public import Lemma.Set.Preperiodic
public import Lean.Elab.Tactic.Omega
open Set

public section

example : Function.forwardOrbit (id : ℕ → ℕ) 5 = {5} := by
  ext y
  simp [Function.forwardOrbit]

example : Function.IsPreperiodicPt (fun x : ℕ => x) 5 := by
  change Function.IsPreperiodicPt id 5
  rw [Function.IsPreperiodicPt, Function.forwardOrbit]
  exact (Set.finite_singleton 5).subset (by rintro y ⟨n, rfl⟩; simp)

example : (5 : ℕ) ∈ Function.periodicPts id :=
  Function.mk_mem_periodicPts Nat.zero_lt_one (Function.is_periodic_id 1 5)

example : ¬Function.IsStrictlyPreperiodicPt id (5 : ℕ) := by
  rintro ⟨_, hnot⟩
  exact hnot (Function.mk_mem_periodicPts Nat.zero_lt_one (Function.is_periodic_id 1 5))

example : Function.IsPreperiodicPt (fun _ : ℕ => 0) 7 := by
  rw [Function.IsPreperiodicPt, Function.forwardOrbit]
  refine (Set.finite_singleton 7 |>.insert 0).subset ?_
  rintro y ⟨n, rfl⟩
  match n with
  | 0 => simp
  | k + 1 => simp [Function.iterate_succ_apply']

example : Function.IsPreperiodicPtOfType (fun _ : ℕ => (0 : ℕ)) 1 1 7 := by
  constructor
  · omega
  · rfl

