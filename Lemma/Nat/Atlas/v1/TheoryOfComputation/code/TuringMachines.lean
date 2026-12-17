module
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.TheoryOfComputation.code.TuringMachines.Part3
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open TuringMachine Direction


/--
[TM.step_of_accept](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/TuringMachines.lean)
-/
@[path]
private lemma step_of_accept_path
  [DecidableEq Q]
  {M : TM Q Γ}
  {c : Config Q Γ}
-- given
  (h : M.isAcceptConfig c) :
-- imply
  M.step c = c := by
-- proof
  simp only [TM.step, TM.isAcceptConfig] at *
  simp [h]

/--
[TM.step_of_reject](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/TuringMachines.lean)
-/
@[path]
private lemma step_of_reject_path
  [DecidableEq Q]
  {M : TM Q Γ}
  {c : Config Q Γ}
-- given
  (h : M.isRejectConfig c) :
-- imply
  M.step c = c := by
-- proof
  simp only [TM.step, TM.isRejectConfig] at *
  simp [h]

/--
[TM.step_of_halt](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/TuringMachines.lean)
-/
@[path]
private lemma step_of_halt_path
  [DecidableEq Q]
  {M : TM Q Γ}
  {c : Config Q Γ}
-- given
  (h : M.isHaltConfig c) :
-- imply
  M.step c = c := by
-- proof
  obtain h | h := h
  · exact step_of_accept_path (c := c) h
  · exact step_of_reject_path (c := c) h

/--
[TM.accepts_stable](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/TuringMachines.lean)
-/
@[path]
private lemma accepts_stable_path
  [DecidableEq Q]
  {M : TM Q Γ}
  {c : Config Q Γ}
  {n : ℕ}
-- given
  (h : M.isAcceptConfig c) :
-- imply
  M.isAcceptConfig (M.run c n) := by
-- proof
  induction n with
  | zero => exact h
  | succ n ih =>
    simp only [TM.run]
    rwa [step_of_accept_path (c := M.run c n) ih]

/--
[TM.run_of_isHaltConfig](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/TuringMachines.lean)
-/
@[path]
private lemma run_of_isHaltConfig_path
  [DecidableEq Q]
  {M : TM Q Γ}
  {c : Config Q Γ}
  {n : ℕ}
-- given
  (h : M.isHaltConfig c) :
-- imply
  M.run c n = c := by
-- proof
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [TM.run]
    rw [ih]
    exact step_of_halt_path (c := c) h

/--
[TM.run_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/TuringMachines.lean)
-/
@[path]
private lemma run_zero_path
  [DecidableEq Q]
  {M : TM Q Γ}
  {c : Config Q Γ} :
-- imply
  M.run c 0 = c :=
-- proof
  rfl

/--
[TM.run_succ](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/TuringMachines.lean)
-/
@[path]
private lemma run_succ_path
  [DecidableEq Q]
  {M : TM Q Γ}
  {c : Config Q Γ}
  {n : ℕ} :
-- imply
  M.run c (n + 1) = M.step (M.run c n) :=
-- proof
  rfl

/--
[countingTM_step_state](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/TuringMachines.lean)
-/
@[path]
private lemma countingTM_step_state_path
  {b : Γ}
  {s : Set Γ}
  {c : Config ℕ Γ}
-- given
  (h : b ∉ s)
  (h' : c.state ≥ 2) :
-- imply
  ((countingTM b s h).step c).state = c.state + 1 := by
-- proof
  simp only [TM.step, countingTM]
  have h1 : ¬(c.state = 0 ∨ c.state = 1) := by
    rintro (h0 | h1)
    ·
      rw [h0] at h'
      omega
    ·
      rw [h1] at h'
      omega
  simp [h1]

/--
[countingTM_run_state](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/TuringMachines.lean)
-/
@[path]
private lemma countingTM_run_state_path
  {b : Γ}
  {s : Set Γ}
  {c : Config ℕ Γ}
  {n : ℕ}
-- given
  (h : b ∉ s)
  (h' : c.state = 2) :
-- imply
  ((countingTM b s h).run c n).state = 2 + n := by
-- proof
  induction n with
  | zero => simp [TM.run, h']
  | succ n ih =>
    have hrun : ((countingTM b s h).run c n).state ≥ 2 := by
      rw [ih]
      omega
    simp only [TM.run]
    rw [countingTM_step_state_path h hrun]
    omega

/--
[isTuringEnumerable_of_isTuringRecognizable](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/TuringMachines.lean)
-/
@[path]
private lemma main
  {A : Set (List Γ)}
-- given
  (h : IsTuringRecognizable A) :
-- imply
  IsTuringEnumerable A := by
-- proof
  obtain ⟨Q_M, hDecEq, M, hLang⟩ := h
  let : DecidableEq Q_M := hDecEq
  let cTM := countingTM M.blank M.inputAlpha M.blank_not_in_inputAlpha
  let E : TuringEnumerator ℕ Γ := {
    toTM := cTM
    prints := fun c => {w | M.isAcceptConfig (M.runOnInput w (c.state - 2))}
  }
  refine ⟨ℕ, inferInstance, E, ?_⟩
  subst hLang
  ext w
  simp only [TuringEnumerator.language, Set.mem_ofPred_eq, TM.language, TM.accepts]
  constructor
  ·
    rintro ⟨n, hw⟩
    have hstate : (E.run n).state = 2 + n := by
      simp only [TuringEnumerator.run, E, cTM]
      apply countingTM_run_state_path
      simp [TuringEnumerator.initConfig, countingTM]
    change M.isAcceptConfig (M.runOnInput w ((E.run n).state - 2)) at hw
    rw [hstate] at hw
    simp only [Nat.add_sub_cancel_left] at hw
    exact ⟨n, hw⟩
  ·
    rintro ⟨n, hw⟩
    refine ⟨n, ?_⟩
    change M.isAcceptConfig (M.runOnInput w ((E.run n).state - 2))
    have hstate : (E.run n).state = 2 + n := by
      simp only [TuringEnumerator.run, E, cTM]
      apply countingTM_run_state_path
      simp [TuringEnumerator.initConfig, countingTM]
    rw [hstate]
    simp only [Nat.add_sub_cancel_left]
    exact hw

public abbrev TuringMachine.TM.step_of_accept
  {Q : Type}
  {Γ : Type}
  [DecidableEq Q]
  {M : TM Q Γ}
  (c : Config Q Γ)
-- given
  (h : M.isAcceptConfig c) :
-- imply
  M.step c = c :=
-- proof
  _root_.step_of_accept_path (c := c) h

public abbrev TuringMachine.TM.step_of_reject
  {Q : Type}
  {Γ : Type}
  [DecidableEq Q]
  {M : TM Q Γ}
  (c : Config Q Γ)
-- given
  (h : M.isRejectConfig c) :
-- imply
  M.step c = c :=
-- proof
  _root_.step_of_reject_path (c := c) h

public abbrev TuringMachine.TM.step_of_halt
  {Q : Type}
  {Γ : Type}
  [DecidableEq Q]
  {M : TM Q Γ}
  {c : Config Q Γ}
-- given
  (h : M.isHaltConfig c) :
-- imply
  M.step c = c :=
-- proof
  _root_.step_of_halt_path h

public abbrev TuringMachine.TM.accepts_stable
  {Q : Type}
  {Γ : Type}
  [DecidableEq Q]
  {M : TM Q Γ}
  {c : Config Q Γ}
  {n : ℕ}
-- given
  (h : M.isAcceptConfig c) :
-- imply
  M.isAcceptConfig (M.run c n) :=
-- proof
  _root_.accepts_stable_path h

public abbrev TuringMachine.TM.run_of_isHaltConfig
  {Q : Type}
  {Γ : Type}
  [DecidableEq Q]
  {M : TM Q Γ}
  {c : Config Q Γ}
  {n : ℕ}
-- given
  (h : M.isHaltConfig c) :
-- imply
  M.run c n = c :=
-- proof
  _root_.run_of_isHaltConfig_path h

public abbrev TuringMachine.TM.run_zero
  {Q : Type}
  {Γ : Type}
  [DecidableEq Q]
  {M : TM Q Γ}
  {c : Config Q Γ} :
-- imply
  M.run c 0 = c :=
-- proof
  _root_.run_zero_path

public abbrev TuringMachine.TM.run_succ
  {Q : Type}
  {Γ : Type}
  [DecidableEq Q]
  {M : TM Q Γ}
  {c : Config Q Γ}
  {n : ℕ} :
-- imply
  M.run c (n + 1) = M.step (M.run c n) :=
-- proof
  _root_.run_succ_path

public abbrev TuringMachine.countingTM_step_state
  {Γ : Type}
  {blank : Γ}
  {inputAlpha : Set Γ}
  {c : Config ℕ Γ}
-- given
  (h : blank ∉ inputAlpha)
  (hc : c.state ≥ 2) :
-- imply
  ((countingTM blank inputAlpha h).step c).state = c.state + 1 :=
-- proof
  _root_.countingTM_step_state_path h hc

public abbrev TuringMachine.countingTM_run_state
  {Γ : Type}
  {blank : Γ}
  {inputAlpha : Set Γ}
  {c : Config ℕ Γ}
  {n : ℕ}
-- given
  (h : blank ∉ inputAlpha)
  (hc : c.state = 2) :
-- imply
  ((countingTM blank inputAlpha h).run c n).state = 2 + n :=
-- proof
  _root_.countingTM_run_state_path h hc

public abbrev TuringMachine.isTuringEnumerable_of_isTuringRecognizable
  {Γ : Type}
  {A : Set (List Γ)}
-- given
  (h : IsTuringRecognizable A) :
-- imply
  IsTuringEnumerable A :=
-- proof
  main h


-- created on 2026-10-23
-- updated on 2026-12-16
