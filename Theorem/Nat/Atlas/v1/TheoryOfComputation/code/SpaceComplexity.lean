module

public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.TheoryOfComputation.code.SpaceComplexity.Part7

public section

open Computability TuringMachine SpaceComplexity
open TuringMachine
open NPCompleteness


namespace SpaceComplexity

/--
[step_halted](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/SpaceComplexity.lean)
-/
lemma step_halted
  {Q Γ : Type}
  [DecidableEq Q]
  {M : TM Q Γ}
  {c : Config Q Γ}
-- given
  (hc : M.isHaltConfig c) :
-- imply
  M.step c = c := by
-- proof
  unfold TM.step TM.isHaltConfig TM.isAcceptConfig TM.isRejectConfig at *
  simp [hc]

end SpaceComplexity

namespace SpaceComplexity

/--
[run_halted](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/SpaceComplexity.lean)
-/
lemma run_halted
  {Q Γ : Type}
  [DecidableEq Q]
  {M : TM Q Γ}
  {c : Config Q Γ}
  {k : ℕ}
-- given
  (hk : M.isHaltConfig (M.run c k)) :
-- imply
  ∀ m, k ≤ m → M.run c m = M.run c k := by
-- proof
  intro m hm
  induction m with
  | zero =>
    have : k = 0 := by omega
    subst this; rfl
  | succ m ih =>
    by_cases hkm : k ≤ m
    · simp only [TM.run]
      rw [ih hkm]
      exact step_halted hk
    · have : k = m + 1 := by omega
      subst this
      rfl

end SpaceComplexity

namespace SpaceComplexity

/--
[tmSpaceUsed_le_steps](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/SpaceComplexity.lean)
-/
lemma tmSpaceUsed_le_steps
  {Q Γ : Type}
  [DecidableEq Q]
  {M : TM Q Γ}
  {w : List Γ}
  {n : ℕ} :
-- imply
  TMSpaceUsed M w n ≤ n + 1 := by
-- proof
  unfold TMSpaceUsed
  calc Finset.card ((Finset.range (n + 1)).image (fun k => (M.runOnInput w k).headPos))
    ≤ (Finset.range (n + 1)).card := Finset.card_image_le
    _ = n + 1 := Finset.card_range (n + 1)

end SpaceComplexity

namespace SpaceComplexity

/--
[tmSpaceUsed_halted_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/SpaceComplexity.lean)
-/
lemma tmSpaceUsed_halted_eq
  {Q Γ : Type}
  [DecidableEq Q]
  {M : TM Q Γ}
  {w : List Γ}
  {k n : ℕ}
-- given
  (hk : M.isHaltConfig (M.runOnInput w k))
  (hkn : k ≤ n) :
-- imply
  TMSpaceUsed M w n = TMSpaceUsed M w k := by
-- proof
  unfold TMSpaceUsed TM.runOnInput
  congr 1
  ext p
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨j, hj, hjp⟩
    by_cases hjk : j ≤ k
    · exact ⟨j, by omega, hjp⟩
    · simp only [not_le] at hjk
      have : M.run (M.initConfig w) j = M.run (M.initConfig w) k :=
        run_halted hk j (by omega)
      rw [this] at hjp
      exact ⟨k, by omega, hjp⟩
  · rintro ⟨j, hj, hjp⟩
    exact ⟨j, by omega, hjp⟩

end SpaceComplexity

namespace SpaceComplexity

/--
[TIME_subset_SPACE](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/SpaceComplexity.lean)
-/
lemma TIME_subset_SPACE
  {Γ : Type}
  {t : ℕ → ℕ}
  {A : Set (List Γ)}
-- given
  (ht : ∀ n, n ≤ t n) :
-- imply
  TuringMachine.InTIME t A → InSPACE t A := by
-- proof
  intro ⟨Q, _, hDecEq, M, t', hDec, hTime, hBigO⟩
  refine ⟨Q, inferInstance, hDecEq, M, ?_, ?_⟩
  · exact hDec.2
  ·
    refine ⟨fun n => t' n + 1, ?_, ?_⟩
    ·
      obtain ⟨c, n₀, hc, hBound⟩ := hBigO
      refine ⟨c + 1, max n₀ 1, by omega, ?_⟩
      intro n hn
      have hn₀ : n₀ ≤ n := le_of_max_le_left hn
      have hn1 : 1 ≤ n := le_of_max_le_right hn
      have ht' := hBound n hn₀
      have htn : 1 ≤ t n := le_trans hn1 (ht n)
      simp only [Nat.add_mul, Nat.one_mul] at *
      omega
    ·
      constructor
      · exact hDec.1
      · intro w n hHalt
        have hHaltT : M.isHaltConfig (M.runOnInput w (t' w.length)) := hTime w
        by_cases hn : n ≤ t' w.length
        · calc TMSpaceUsed M w n
          ≤ n + 1 := tmSpaceUsed_le_steps
          _ ≤ t' w.length + 1 := by omega
        · simp only [not_le] at hn
          calc TMSpaceUsed M w n
            = TMSpaceUsed M w (t' w.length) :=
              tmSpaceUsed_halted_eq hHaltT (by omega)
            _ ≤ t' w.length + 1 := tmSpaceUsed_le_steps

end SpaceComplexity

namespace SpaceComplexity

/--
[P_subset_PSPACE](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/SpaceComplexity.lean)
-/
lemma P_subset_PSPACE
  {Γ : Type}
  {A : Set (List Γ)} :
-- imply
  TuringMachine.InP A → InPSPACE A := by
-- proof
  intro ⟨k, hTIME⟩
  use k + 1
  apply TIME_subset_SPACE (t := fun n => n ^ (k + 1))
  ·
    intro n
    by_cases hn : n = 0
    · simp [hn]
    · calc n = n ^ 1 := (Nat.pow_one n).symm
      _ ≤ n ^ (k + 1) := Nat.pow_le_pow_right (Nat.pos_of_ne_zero hn) (by omega)
  ·
    obtain ⟨Q, _, hDecEq, M, t', hDec, hTime, c, n₀, hc, hBound⟩ := hTIME
    refine ⟨Q, inferInstance, hDecEq, M, t', hDec, hTime, c, max n₀ 1, hc, ?_⟩
    intro n hn
    have hn₀ : n₀ ≤ n := le_of_max_le_left hn
    have hn1 : 1 ≤ n := le_of_max_le_right hn
    calc t' n ≤ c * n ^ k := hBound n hn₀
      _ ≤ c * n ^ (k + 1) := by
        apply Nat.mul_le_mul_left
        exact Nat.pow_le_pow_right (by omega) (by omega)

end SpaceComplexity

namespace SpaceComplexity

/--
[run_periodic_of_config_repeat](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/SpaceComplexity.lean)
-/
lemma run_periodic_of_config_repeat
  {Q Γ : Type}
  [DecidableEq Q]
  {M : TM Q Γ}
  {c₀ : Config Q Γ}
  {i j : ℕ}
-- given
  (_hij : i < j)
  (hrepeat : M.run c₀ i = M.run c₀ j) :
-- imply
  ∀ k, M.run c₀ (i + k) = M.run c₀ (j + k) := by
-- proof
  intro k
  induction k with
  | zero => simp [hrepeat]
  | succ k ih =>
    show M.step (M.run c₀ (i + k)) = M.step (M.run c₀ (j + k))
    rw [ih]

end SpaceComplexity

namespace SpaceComplexity

/--
[not_halts_of_config_repeat](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/SpaceComplexity.lean)
-/
lemma not_halts_of_config_repeat
  {Q Γ : Type}
  [DecidableEq Q]
  {M : TM Q Γ}
  {w : List Γ}
  {i j : ℕ}
-- given
  (hij : i < j)
  (hrepeat : M.runOnInput w i = M.runOnInput w j)
  (hNotHalt : ¬M.isHaltConfig (M.runOnInput w i)) :
-- imply
  ¬M.halts w := by
-- proof
  intro ⟨n, hn⟩
  unfold TM.runOnInput at hrepeat hNotHalt hn
  have hperiodic := run_periodic_of_config_repeat hij hrepeat
  have hjsub : 1 ≤ j - i := by omega
  have hperiodic_shift : ∀ m : ℕ,
    M.run (M.initConfig w) (i + m * (j - i)) = M.run (M.initConfig w) i := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      have hle : i ≤ j := Nat.le_of_lt hij
      have hstep : i + (m + 1) * (j - i) = j + m * (j - i) := by
        rw [Nat.succ_mul]; omega
      rw [show i + (m + 1) * (j - i) = j + m * (j - i) from hstep]
      rw [← hperiodic (m * (j - i)), ihm]
  by_cases hni : n < i
  ·
    have h := run_halted hn i (by omega)
    rw [h] at hNotHalt
    exact hNotHalt hn
  ·
    push Not at hni
    obtain ⟨m, hm⟩ : ∃ m : ℕ, n ≤ i + m * (j - i) := by
      use n
      calc n = n * 1 := (Nat.mul_one n).symm
        _ ≤ n * (j - i) := Nat.mul_le_mul_left n hjsub
        _ ≤ i + n * (j - i) := Nat.le_add_left _ _
    have hNotHalt_m : ¬M.isHaltConfig (M.run (M.initConfig w) (i + m * (j - i))) := by
      rw [hperiodic_shift m]; exact hNotHalt
    have h := run_halted hn (i + m * (j - i)) hm
    rw [h] at hNotHalt_m
    exact hNotHalt_m hn
end SpaceComplexity
namespace SpaceComplexity

end SpaceComplexity

namespace SpaceComplexity

/--
[tape_unchanged_at_unvisited](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/SpaceComplexity.lean)
-/
lemma tape_unchanged_at_unvisited
  {Q Γ : Type}
  [DecidableEq Q]
  {M : TM Q Γ}
  {c₀ : Config Q Γ}
  {n : ℕ}
  {p : ℤ}
-- given
  (hp : ∀ k, k ≤ n → (M.run c₀ k).headPos ≠ p) :
-- imply
  (M.run c₀ n).tape p = c₀.tape p := by
-- proof
  induction n with
  | zero => simp [TM.run]
  | succ n ih =>
    simp only [TM.run]
    have ih' := ih (fun k hk => hp k (by omega))
    have hp_n : (M.run c₀ n).headPos ≠ p := hp n (by omega)
    unfold TM.step; split
    · exact ih'
    · simp only; rw [Function.update_of_ne hp_n.symm]; exact ih'

end SpaceComplexity

namespace SpaceComplexity

/--
[configs_eq_of_encode_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/SpaceComplexity.lean)
-/
lemma configs_eq_of_encode_eq
  {Q Γ : Type}
  [DecidableEq Q]
  {M : TM Q Γ}
  {c₀ : Config Q Γ}
  {i j N : ℕ}
  {S : Finset ℤ}
-- given
  (hiN : i ≤ N)
  (hjN : j ≤ N)
  (hS : ∀ k, k ≤ N → (M.run c₀ k).headPos ∈ S)
  (hstate : (M.run c₀ i).state = (M.run c₀ j).state)
  (hhead : (M.run c₀ i).headPos = (M.run c₀ j).headPos)
  (htape : ∀ p ∈ S, (M.run c₀ i).tape p = (M.run c₀ j).tape p) :
-- imply
  M.run c₀ i = M.run c₀ j := by
-- proof
  have : (M.run c₀ i).tape = (M.run c₀ j).tape := by
    funext p
    by_cases hp : p ∈ S
    · exact htape p hp
    · rw [tape_unchanged_at_unvisited (p := p) (n := i)
      (fun k hk habs => hp (habs ▸ hS k (by omega))),
      tape_unchanged_at_unvisited (p := p) (n := j)
      (fun k hk habs => hp (habs ▸ hS k (by omega)))]
  cases hi : M.run c₀ i; cases hj : M.run c₀ j; simp_all

end SpaceComplexity

/--
[SpaceComplexity.SPACE_subset_TIME_exp](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/SpaceComplexity.lean)
-/
lemma SpaceComplexity.SPACE_subset_TIME_exp
  {Γ : Type}
  [Fintype Γ]
  {t : ℕ → ℕ}
  {A : Set (List Γ)}
-- given
  (ht : ∀ n, n ≤ t n) :
-- imply
  SpaceComplexity.InSPACE t A → ∃ c : ℕ, TuringMachine.InTIME (fun n => c ^ t n) A := by
-- proof
  sorry

namespace SpaceComplexity

/--
[TIME_SPACE_relationship](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/SpaceComplexity.lean)
-/
lemma TIME_SPACE_relationship
  {Γ : Type}
  [Fintype Γ]
  {t : ℕ → ℕ}
  {A : Set (List Γ)}
-- given
  (ht : ∀ n, n ≤ t n) :
-- imply
  (TuringMachine.InTIME t A → InSPACE t A) ∧ (InSPACE t A → ∃ c : ℕ, TuringMachine.InTIME (fun n => c ^ t n) A) :=
-- proof
  ⟨TIME_subset_SPACE ht, SPACE_subset_TIME_exp ht⟩
end SpaceComplexity
/- **`NTIME(t(n)) ⊆ SPACE(t(n))`** (Sipser): a nondeterministic machine running in time
`t` can be simulated by a deterministic machine using space `t`. (Placeholder; proof
deferred.) -/
namespace SpaceComplexity
open NPCompleteness

end SpaceComplexity

namespace SpaceComplexity

/--
[IsBigO_of_le_eventually](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/SpaceComplexity.lean)
-/
lemma IsBigO_of_le_eventually
  {f g₁ g₂ : ℕ → ℕ}
-- given
  (hf : TuringMachine.IsBigO f g₁)
  (hle : ∃ n₀, ∀ n, n₀ ≤ n → g₁ n ≤ g₂ n) :
-- imply
  TuringMachine.IsBigO f g₂ := by
-- proof
  obtain ⟨c, n₀, hc, hBound⟩ := hf
  obtain ⟨n₁, hle⟩ := hle
  refine ⟨c, max n₀ n₁, hc, fun n hn => ?_⟩
  have hn₀ : n₀ ≤ n := le_of_max_le_left hn
  have hn₁ : n₁ ≤ n := le_of_max_le_right hn
  calc f n ≤ c * g₁ n := hBound n hn₀
    _ ≤ c * g₂ n := Nat.mul_le_mul_left c (hle n hn₁)

end SpaceComplexity

namespace SpaceComplexity

/--
[InNTIME_mono](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/SpaceComplexity.lean)
-/
lemma InNTIME_mono
  {Γ : Type}
  {t₁ t₂ : ℕ → ℕ}
  {A : Set (List Γ)}
-- given
  (hle : ∃ n₀, ∀ n, n₀ ≤ n → t₁ n ≤ t₂ n)
  (h : TuringMachine.InNTIME t₁ A) :
-- imply
  TuringMachine.InNTIME t₂ A := by
-- proof
  obtain ⟨Q, _, hDecEq, M, t', hDec, hTime, hBigO⟩ := h
  exact ⟨Q, inferInstance, hDecEq, M, t', hDec, hTime, IsBigO_of_le_eventually hBigO hle⟩

end SpaceComplexity

namespace SpaceComplexity

/--
[le_pow_of_pos](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/SpaceComplexity.lean)
-/
lemma le_pow_of_pos
  {k : ℕ}
  {n : ℕ}
-- given
  (hk : 1 ≤ k) :
-- imply
  n ≤ n ^ k := by
-- proof
  obtain rfl | hn := Nat.eq_or_lt_of_le (Nat.zero_le n)
  · simp
  · calc n = n ^ 1 := (Nat.pow_one n).symm
    _ ≤ n ^ k := Nat.pow_le_pow_right hn hk

end SpaceComplexity

namespace SpaceComplexity

/--
[QBF.existsPlayerWins_iff_eval](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/SpaceComplexity.lean)
-/
lemma QBF.existsPlayerWins_iff_eval
  {σ : BoolAssignment}
  {ψ : QBF} :
-- imply
  ψ.ExistsPlayerWins σ ↔ ψ.eval σ = true := by
-- proof
  induction ψ generalizing σ with
  | body φ => simp [QBF.ExistsPlayerWins, QBF.eval]
  | exists_ x ψ ih =>
    simp only [QBF.ExistsPlayerWins, QBF.eval]
    rw [ih (σ := Function.update σ x true), ih (σ := Function.update σ x false)]
    simp [Bool.or_eq_true]
  | forall_ x ψ ih =>
    simp only [QBF.ExistsPlayerWins, QBF.eval]
    rw [ih (σ := Function.update σ x true), ih (σ := Function.update σ x false)]
    simp [Bool.and_eq_true]

end SpaceComplexity

namespace SpaceComplexity

/--
[QBF.existsPlayerWins_iff_isTrue](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/SpaceComplexity.lean)
-/
lemma QBF.existsPlayerWins_iff_isTrue
  {ψ : QBF} :
-- imply
  ψ.ExistsPlayerWins (fun _ => false) ↔ ψ.IsTrue :=
-- proof
  QBF.existsPlayerWins_iff_eval

end SpaceComplexity

namespace SpaceComplexity

/--
[formulaGameLanguage_eq_TQBF](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/SpaceComplexity.lean)
-/
lemma formulaGameLanguage_eq_TQBF :
-- imply
  {ψ : QBF | ψ.IsFullyQuantified ∧ ψ.ExistsPlayerWins (fun _ => false)} = TQBF := by
-- proof
  ext ψ
  simp only [Set.mem_setOf_eq, TQBF]
  constructor
  · rintro ⟨hfq, hw⟩
    exact ⟨hfq, ψ.existsPlayerWins_iff_isTrue.mp hw⟩
  · rintro ⟨hfq, ht⟩
    exact ⟨hfq, ψ.existsPlayerWins_iff_isTrue.mpr ht⟩

end SpaceComplexity

namespace SpaceComplexity

/--
[NTM.canYield_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/SpaceComplexity.lean)
-/
lemma NTM.canYield_zero
  {Q : Type}
  {Γ : Type}
  [DecidableEq Q]
  {M : NTM Q Γ}
  {c₁ c₂ : Config Q Γ} :
-- imply
  M.CanYield c₁ c₂ 0 ↔ c₁ = c₂ := by
-- proof
  simp [NTM.CanYield]

end SpaceComplexity

namespace SpaceComplexity

/--
[NTM.canYield_succ](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/SpaceComplexity.lean)
-/
lemma NTM.canYield_succ
  {Q : Type}
  {Γ : Type}
  [DecidableEq Q]
  {M : NTM Q Γ}
  {c₁ c₂ : Config Q Γ}
  {b : ℕ} :
-- imply
  M.CanYield c₁ c₂ b → M.CanYield c₁ c₂ (b + 1) := by
-- proof
  intro h
  induction b generalizing c₁ with
  | zero =>
    simp [NTM.CanYield] at h
    simp [NTM.CanYield, h]
  | succ n ih =>
    simp only [NTM.CanYield] at h ⊢
    obtain rfl | ⟨c_mid, hstep, hrest⟩ := h
    · left; rfl
    · right; exact ⟨c_mid, hstep, ih hrest⟩

end SpaceComplexity

namespace SpaceComplexity

/--
[NTM.canYield_of_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/SpaceComplexity.lean)
-/
lemma NTM.canYield_of_le
  {Q : Type}
  {Γ : Type}
  [DecidableEq Q]
  {M : NTM Q Γ}
  {c₁ c₂ : Config Q Γ}
  {b b' : ℕ}
-- given
  (hle : b ≤ b')
  (h : M.CanYield c₁ c₂ b) :
-- imply
  M.CanYield c₁ c₂ b' := by
-- proof
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction k with
  | zero => simpa using h
  | succ n ih =>
    rw [Nat.add_succ]
    exact NTM.canYield_succ (ih (by omega))
end SpaceComplexity
/- **Core of Savitch's theorem** (Sipser, Theorem 8.5): given an NTM `N` running in
space `g`, construct a deterministic TM `M` recognizing the same language that decides
membership using space `O(g²)` via the recursive `CANYIELD` procedure. (Placeholder.) -/
namespace SpaceComplexity

end SpaceComplexity

namespace SpaceComplexity

/--
[tqbfNTM_language](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/SpaceComplexity.lean)
-/
lemma tqbfNTM_language
  {Γ : Type}
  [Inhabited Γ]
  [DecidableEq Γ]
  [Fintype Γ]
  {enc : QBFEncoding Γ} :
-- imply
  (tqbfNTM enc).language = tqbfLanguage enc := by
-- proof
  sorry

end SpaceComplexity

namespace SpaceComplexity

/--
[tqbfNTM_runs_in_linear_space](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/SpaceComplexity.lean)
-/
lemma tqbfNTM_runs_in_linear_space
  {Γ : Type}
  [Inhabited Γ]
  [DecidableEq Γ]
  [Fintype Γ]
  {enc : QBFEncoding Γ} :
-- imply
  ∃ g : ℕ → ℕ, IsAsympBoundedBy g id ∧ (tqbfNTM enc).RunsInSpace g := by
-- proof
  sorry

end SpaceComplexity

namespace SpaceComplexity

/--
[tqbfBaseBody_vars](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/SpaceComplexity.lean)
-/
lemma tqbfBaseBody_vars
  {n : ℕ} :
-- imply
  (tqbfBaseBody n).vars = Finset.range n := by
-- proof
  induction n with
  | zero => simp [tqbfBaseBody, NPCompleteness.BoolFormula.vars, Finset.range_zero]
  | succ k ih =>
    simp only [tqbfBaseBody, NPCompleteness.BoolFormula.vars, ih]
    ext x
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_range]
    omega

end SpaceComplexity

namespace SpaceComplexity

/--
[freeVars_quantifyHalving](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/SpaceComplexity.lean)
-/
lemma freeVars_quantifyHalving
  {q : QBF}
  {configSize : ℕ}
  {n : ℕ} :
-- imply
  (quantifyHalving q configSize n).freeVars = q.freeVars \ Finset.range n := by
-- proof
  induction n with
  | zero => simp [quantifyHalving, Finset.range_zero]
  | succ k ih =>
    simp only [quantifyHalving]
    split
    ·
      simp only [QBF.freeVars, ih, Finset.erase_eq]
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_range]
      constructor
      · intro ⟨⟨hx1, hx2⟩, hne⟩; exact ⟨hx1, by omega⟩
      · intro ⟨hx1, hx2⟩; exact ⟨⟨hx1, by omega⟩, by omega⟩
    ·
      simp only [QBF.freeVars, ih, Finset.erase_eq]
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_range]
      constructor
      · intro ⟨⟨hx1, hx2⟩, hne⟩; exact ⟨hx1, by omega⟩
      · intro ⟨hx1, hx2⟩; exact ⟨⟨hx1, by omega⟩, by omega⟩

end SpaceComplexity

namespace SpaceComplexity

/--
[buildTQBFFormula_isFullyQuantified](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/SpaceComplexity.lean)
-/
lemma buildTQBFFormula_isFullyQuantified
  {Q : Type}
  [DecidableEq Q]
  {Γ : Type}
  {M : TM Q Γ}
  {w : List Γ}
  {spacebound : ℕ} :
-- imply
  (buildTQBFFormula M w spacebound).IsFullyQuantified := by
-- proof
  unfold buildTQBFFormula QBF.IsFullyQuantified
  simp only []
  rw [freeVars_quantifyHalving]
  simp [QBF.freeVars, tqbfBaseBody_vars]

end SpaceComplexity

namespace SpaceComplexity

/--
[ggNTM_language](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/SpaceComplexity.lean)
-/
lemma ggNTM_language
  {Γ : Type}
  [Inhabited Γ]
  [DecidableEq Γ]
  [Fintype Γ]
  {enc : GGEncoding Γ} :
-- imply
  (ggNTM enc).language = ggLanguage enc := by
-- proof
  sorry

end SpaceComplexity


-- created on 2026-10-23
-- updated on 2026-10-28
end
