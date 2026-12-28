import Mathlib
import Initialize.Tactic.Attr.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Def.Combinatorics.Enumerative.ULDMotzkinNumberOfRankR.Part2
import Lemma.Finset.Enumerative.ULDMotzkinNumberOfRankR
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Def.Nat.SimeqProdFinAdd_1BoolSum_FinMul2
import Def.Nat.SimeqSum_FinMul2_ULDMotzkinStep_Fun_1
open MetaMathlibExt


/--
[step_weight](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/CubicLatticeColoredMotzkin.lean)
-/
@[path]
private lemma step_weight
  {n : ℕ}
-- given
  (x : Fin (n + 1) × Bool) :
-- imply
  Sum.elim (fun b : Bool => if b = true then (1 : ℤ) else -1)
    (fun _ : Fin (2 * n) => (0 : ℤ)) (cubeToMotzkinStep n x) =
    (if x.1 = Fin.last n then (if x.2 = true then (1 : ℤ) else -1) else 0) := by
-- proof
  unfold cubeToMotzkinStep
  if h : x.1 = Fin.last n then
    simp [Sum.elim_inl, h]
  else
    simp [Sum.elim_inr, h]

/--
[stepHeight_motzkinStepEquiv](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/CubicLatticeColoredMotzkin.lean)
-/
@[path]
private lemma stepHeight_motzkinStepEquiv
  {n : ℕ}
-- given
  (y : Sum Bool (Fin (2 * n))) :
-- imply
  ULDMotzkin.stepHeight 1 (fun _ => 1) (2 * n) (fun _ => 1) (n.motzkinStepEquiv y) =
    Sum.elim (fun b : Bool => if b = true then (1 : ℤ) else -1)
      (fun _ : Fin (2 * n) => (0 : ℤ)) y := by
-- proof
  cases y with
  | inl b => cases b <;> simp [Nat.motzkinStepEquiv, ULDMotzkin.stepHeight]
  | inr _ => simp [Nat.motzkinStepEquiv, ULDMotzkin.stepHeight]

/--
[card_eq_uldMotzkinNumber](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/CubicLatticeColoredMotzkin.lean)
-/
@[path]
private lemma card_eq_uldMotzkinNumber [Fintype α]
  {n : ℕ}
-- given
  (k : ℕ)
  (w : α → ℤ)
  (e : α ≃ ULDMotzkin.ULDMotzkinStep 1 (fun _ => 1) (2 * n) (fun _ => 1))
  (h' : ∀ a, ULDMotzkin.stepHeight 1 (fun _ => 1) (2 * n) (fun _ => 1) (e a) = w a) :
-- imply
  Fintype.card { p : Fin k → α //
    (∀ t : Fin (k + 1), 0 ≤ ∑ i : Fin t.val, w (p (Fin.castLE (Nat.le_of_lt_succ t.isLt) i))) ∧
    ∑ i : Fin k, w (p i) = 0 } =
  ULDMotzkin.uldMotzkinNumber 1 (fun _ => 1) (2 * n) (fun _ => 1) le_rfl k := by
-- proof
  rw [Finset.Enumerative.ULDMotzkinNumberOfRankR]
  refine Fintype.card_congr (Equiv.subtypeEquiv (Equiv.piCongrRight fun _ => e) fun p => ?_)
  have hpre : ∀ (m : ℕ) (hm : m ≤ k), ∑ i : Fin m, w (p (Fin.castLE hm i)) =
    ULDMotzkin.pathHeight 1 (fun _ => 1) (2 * n) (fun _ => 1) k
      (Equiv.piCongrRight (fun _ => e) p) m := by
    intro m hm
    rw [ULDMotzkin.pathHeight, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dite_eq_left (lt_of_lt_of_le i.isLt hm), ← h']
    rfl
  have htot : ∑ i : Fin k, w (p i) =
    ULDMotzkin.pathHeight 1 (fun _ => 1) (2 * n) (fun _ => 1) k
      (Equiv.piCongrRight (fun _ => e) p) k :=
    hpre k le_rfl
  rw [ULDMotzkin.IsMotzkinPath, ← htot]
  refine and_congr ⟨fun h m hm => ?_, fun h t => ?_⟩ Iff.rfl
  ·
    have hm' := Finset.mem_range.mp hm
    simpa [← hpre m (by omega)] using h ⟨m, hm'⟩
  ·
    rw [hpre]
    exact h t (Finset.mem_range.mpr t.isLt)

/--
[colored_motzkin_card_eq_uldMotzkinNumber](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/CubicLatticeColoredMotzkin.lean)
-/
@[path]
private lemma colored_motzkin_card_eq_uldMotzkinNumber
-- given
  (n k : ℕ) :
-- imply
  Fintype.card { q : Fin k → Sum Bool (Fin (2 * n)) //
    (∀ t : Fin (k + 1), 0 ≤ ∑ i : Fin t.val,
      Sum.elim (fun b : Bool => if b = true then (1 : ℤ) else -1)
        (fun _ : Fin (2 * n) => (0 : ℤ))
        (q (Fin.castLE (Nat.le_of_lt_succ t.isLt) i))) ∧
    ∑ i : Fin k,
      Sum.elim (fun b : Bool => if b = true then (1 : ℤ) else -1)
        (fun _ : Fin (2 * n) => (0 : ℤ)) (q i) = 0 } =
  ULDMotzkin.uldMotzkinNumber 1 (fun _ => 1) (2 * n) (fun _ => 1) le_rfl k :=
-- proof
  card_eq_uldMotzkinNumber k _ n.motzkinStepEquiv stepHeight_motzkinStepEquiv

/--
[cube_lattice_paths_card_eq_uldMotzkinNumber](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/CubicLatticeColoredMotzkin.lean)
-/
@[path]
private lemma cube_lattice_paths_card_eq_uldMotzkinNumber
  {n k : ℕ} :
-- imply
  Fintype.card { p : Fin k → Fin (n + 1) × Bool //
    (∀ t : Fin (k + 1), 0 ≤ ∑ i : Fin t.val,
    (if (p (Fin.castLE (Nat.le_of_lt_succ t.isLt) i)).1 = Fin.last n then
    (if (p (Fin.castLE (Nat.le_of_lt_succ t.isLt) i)).2 = true then (1 : ℤ) else -1)
    else 0)) ∧
    ∑ i : Fin k,
    (if (p i).1 = Fin.last n then
    (if (p i).2 = true then (1 : ℤ) else -1)
    else 0) = 0 } =
    ULDMotzkin.uldMotzkinNumber 1 (fun _ => 1) (2 * n) (fun _ => 1) le_rfl k := by
-- proof
  have h := card_eq_uldMotzkinNumber k
    (fun x : Fin (n + 1) × Bool =>
      if x.1 = Fin.last n then (if x.2 = true then (1 : ℤ) else -1) else 0)
    (n.stepEquiv.trans n.motzkinStepEquiv) fun x => by
      rw [Equiv.trans_apply, stepHeight_motzkinStepEquiv]
      exact step_weight x
  beta_reduce at h
  exact h

/--
[main](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/CubicLatticeColoredMotzkin.lean)
-/
@[path]
private lemma main
  {n k : ℕ} :
-- imply
  Fintype.card { p : Fin k → Fin (n + 1) × Bool //
    (∀ t : Fin (k + 1), 0 ≤ ∑ i : Fin t.val,
    (if (p (Fin.castLE (Nat.le_of_lt_succ t.isLt) i)).1 = Fin.last n then
    (if (p (Fin.castLE (Nat.le_of_lt_succ t.isLt) i)).2 = true then (1 : ℤ) else -1)
    else 0)) ∧
    ∑ i : Fin k,
    (if (p i).1 = Fin.last n then
    (if (p i).2 = true then (1 : ℤ) else -1)
    else 0) = 0 } =
    Fintype.card { q : Fin k → Sum Bool (Fin (2 * n)) //
    (∀ t : Fin (k + 1), 0 ≤ ∑ i : Fin t.val,
    Sum.elim (fun b : Bool => if b = true then (1 : ℤ) else -1)
    (fun _ : Fin (2 * n) => (0 : ℤ))
    (q (Fin.castLE (Nat.le_of_lt_succ t.isLt) i))) ∧
    ∑ i : Fin k,
    Sum.elim (fun b : Bool => if b = true then (1 : ℤ) else -1)
    (fun _ : Fin (2 * n) => (0 : ℤ)) (q i) = 0 } := by
-- proof
  rw [cube_lattice_paths_card_eq_uldMotzkinNumber, colored_motzkin_card_eq_uldMotzkinNumber]


-- created on 2026-10-20
-- updated on 2026-12-28
