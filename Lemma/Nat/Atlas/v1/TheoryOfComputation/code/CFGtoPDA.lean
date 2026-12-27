module
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.TheoryOfComputation.code.ContextFree.Part4
public import Def.v1.Atlas.TheoryOfComputation.code.CFGtoPDA.Part2
public import Inductive.CFGtoPDA.DerivesIn'.refl.stepProducesDerivesIn'
public import Inductive.CFGtoPDA.StepCount.refl.stepStep_C1C2StepCount
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
open ChomskyNormalForm CFGtoPDA ContextFreeGrammar ContextFreeRule


/--
[toPDA_push_list](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/CFGtoPDA.lean)
-/
@[path]
private lemma toPDA_push_list
  {T : Type u_pda}
  {g : ContextFreeGrammar T}
  {L : List (Symbol T g.NT)}
  {i_input : List T}
  {s_stack : List (Option (Symbol T g.NT))} :
-- imply
  (toPDA g).Reaches (QState.pushing L, i_input, s_stack) (QState.loop, i_input, L.reverse.map some ++ s_stack) := by
-- proof
  induction L generalizing s_stack with
  | nil =>
    simp only [List.reverse_nil, List.map_nil, List.nil_append]
    apply Relation.ReflTransGen.single
    have h := PDA.Step.mk (M := toPDA g) (QState.pushing []) QState.loop
      (none : Option T) (none : Option (Option (Symbol T g.NT))) none i_input s_stack
      (by simp [toPDA])
    simpa [Option.toList] using h
  | cons s rest ih =>
    apply Relation.ReflTransGen.head
    ·
      have h := PDA.Step.mk (M := toPDA g) (QState.pushing (s :: rest)) (QState.pushing rest)
        (none : Option T) (none : Option (Option (Symbol T g.NT))) (some (some s)) i_input s_stack
        (by simp [toPDA])
      simpa [Option.toList] using h
    ·
      simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
        List.append_assoc, List.singleton_append] at *
      exact ih

/--
[toPDA_pop_terminal](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/CFGtoPDA.lean)
-/
@[path]
private lemma toPDA_pop_terminal
  {T : Type u_pda}
  {g : ContextFreeGrammar T}
  {t : T}
  {i_input : List T}
  {s_stack : List (Option (Symbol T g.NT))} :
-- imply
  (toPDA g).Reaches (QState.loop, t :: i_input, some (Symbol.terminal t) :: s_stack) (QState.loop, i_input, s_stack) := by
-- proof
  apply Relation.ReflTransGen.single
  have h := PDA.Step.mk (M := toPDA g) QState.loop QState.loop
    (some t) (some (some (Symbol.terminal t))) none i_input s_stack (by simp [toPDA])
  simpa [Option.toList] using h

/--
[toPDA_apply_rule](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/CFGtoPDA.lean)
-/
@[path]
private lemma toPDA_apply_rule
  {T : Type u_pda}
  {g : ContextFreeGrammar T}
  {r : ContextFreeRule T g.NT}
  {i_input : List T}
  {s_stack : List (Option (Symbol T g.NT))}
-- given
  (h_r : r ∈ g.rules) :
-- imply
  (toPDA g).Reaches (QState.loop, i_input, some (Symbol.nonterminal r.input) :: s_stack) (QState.loop, i_input, r.output.map some ++ s_stack) := by
-- proof
  apply Relation.ReflTransGen.head
  ·
    have h := PDA.Step.mk (M := toPDA g) QState.loop (QState.pushing r.output.reverse)
      (none : Option T) (some (some (Symbol.nonterminal r.input))) none i_input s_stack
      (show _ ∈ _ from ⟨r, h_r, rfl, rfl⟩)
    simpa [Option.toList] using h
  ·
    have h := toPDA_push_list (L := r.output.reverse) (i_input := i_input) (s_stack := s_stack)
    simp only [List.reverse_reverse] at h
    exact h

/--
[derivesIn'_zero_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/CFGtoPDA.lean)
-/
@[path]
private lemma derivesIn'_zero_eq
  {T : Type u_pda}
  {g : ContextFreeGrammar T}
  {γ δ : List (Symbol T g.NT)}
-- given
  (h : DerivesIn' g 0 γ δ) :
-- imply
  γ = δ := by
-- proof
  have h' := h
  clear h'
  cases h
  rfl

/--
[derivesIn'_snoc](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/CFGtoPDA.lean)
-/
@[path]
private lemma derivesIn'_snoc
  {T : Type u_pda}
  {g : ContextFreeGrammar T}
  {n : ℕ}
  {γ m_mid δ : List (Symbol T g.NT)}
-- given
  (h : DerivesIn' g n γ m_mid)
  (h_p : g.Produces m_mid δ) :
-- imply
  DerivesIn' g (n + 1) γ δ := by
-- proof
  have h' := h
  clear h'
  induction h with
  | refl => exact DerivesIn'.step h_p (DerivesIn'.refl _)
  | step hprod _ ih => exact DerivesIn'.step hprod (ih h_p)

/--
[derives_to_derivesIn'](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/CFGtoPDA.lean)
-/
@[path]
private lemma derives_to_derivesIn'
  {T : Type u_pda}
  {g : ContextFreeGrammar T}
  {γ δ : List (Symbol T g.NT)}
-- given
  (h : g.Derives γ δ) :
-- imply
  ∃ n, DerivesIn' g n γ δ := by
-- proof
  have h' := h
  clear h'
  induction h with
  | refl => exact ⟨0, DerivesIn'.refl _⟩
  | tail _ hprod ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, derivesIn'_snoc hn hprod⟩

/--
[produces_cons_terminal](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/CFGtoPDA.lean)
-/
@[path]
private lemma produces_cons_terminal
  {T : Type u_pda}
  {g : ContextFreeGrammar T}
  {t : T}
  {γ' δ : List (Symbol T g.NT)}
-- given
  (h : g.Produces (Symbol.terminal t :: γ') δ) :
-- imply
  ∃ δ', δ = Symbol.terminal t :: δ' ∧ g.Produces γ' δ' := by
-- proof
  obtain ⟨r, hr_mem, hr_rew⟩ := h
  rw [ContextFreeRule.rewrites_iff] at hr_rew
  obtain ⟨p, q, hpq1, hpq2⟩ := hr_rew
  cases p with
  | nil => simp at hpq1
  | cons x p' =>
    simp at hpq1; obtain ⟨rfl, rfl⟩ := hpq1
    refine ⟨p' ++ r.output ++ q, ?_, ⟨r, hr_mem, ?_⟩⟩
    · simp [hpq2]
    ·
      convert ContextFreeRule.rewrites_of_exists_parts r p' q using 1
      simp

/--
[derivesIn'_cons_terminal](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/CFGtoPDA.lean)
-/
@[path]
private lemma derivesIn'_cons_terminal
  {T : Type u_pda}
  {g : ContextFreeGrammar T}
  {n : ℕ}
  {t : T}
  {γ' δ : List (Symbol T g.NT)}
-- given
  (h : DerivesIn' g n (Symbol.terminal t :: γ') δ) :
-- imply
  ∃ δ', δ = Symbol.terminal t :: δ' ∧ DerivesIn' g n γ' δ' := by
-- proof
  induction n generalizing γ' δ with
  | zero =>
    have h' := h
    clear h'
    cases h with | refl => exact ⟨γ', rfl, DerivesIn'.refl _⟩
  | succ n ih =>
    have h' := h
    clear h'
    cases h with
    | step hprod hrest =>
      obtain ⟨v', rfl, hprod'⟩ := produces_cons_terminal hprod
      obtain ⟨δ', rfl, hδ'⟩ := ih hrest
      exact ⟨δ', rfl, DerivesIn'.step hprod' hδ'⟩

/--
[derivesIn'_nil_inv](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/CFGtoPDA.lean)
-/
@[path]
private lemma derivesIn'_nil_inv
  {T : Type u_pda}
  {g : ContextFreeGrammar T}
  {n : ℕ}
  {δ : List (Symbol T g.NT)}
-- given
  (h : DerivesIn' g n ([] : List (Symbol T g.NT)) δ) :
-- imply
  n = 0 ∧ δ = [] := by
-- proof
  cases n with
  | zero =>
    have h' := h
    clear h'
    cases h with | refl => exact ⟨rfl, rfl⟩
  | succ n =>
    have h' := h
    clear h'
    cases h with | step hprod _ =>
      obtain ⟨r, _, hr_rew⟩ := hprod
      rw [ContextFreeRule.rewrites_iff] at hr_rew
      obtain ⟨p, _, hpq, _⟩ := hr_rew; simp at hpq

/--
[leftmost_step_n](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/CFGtoPDA.lean)
-/
@[path]
private lemma leftmost_step_n
  {T : Type u_pda}
  {g : ContextFreeGrammar T}
  {n : ℕ}
  {A : g.NT}
  {γ' t_target : List (Symbol T g.NT)}
-- given
  (h : DerivesIn' g (n + 1) (Symbol.nonterminal A :: γ') t_target)
  (h_target : ∀ s ∈ t_target, ∃ t, s = Symbol.terminal t) :
-- imply
  ∃ r ∈ g.rules, r.input = A ∧ ∃ m, m ≤ n ∧ DerivesIn' g m (r.output ++ γ') t_target := by
-- proof
  induction n generalizing A γ' t_target with
  | zero =>
    have h' := h
    clear h'
    cases h with | step hprod hrest =>
    have hv_eq := derivesIn'_zero_eq hrest; subst hv_eq
    obtain ⟨r, hr_mem, hr_rew⟩ := hprod
    rw [ContextFreeRule.rewrites_iff] at hr_rew
    obtain ⟨p, q, hu_eq, hv_eq⟩ := hr_rew
    cases p with
    | nil =>
      simp at hu_eq; obtain ⟨hA, hq⟩ := hu_eq; subst hq; subst hA
      exact ⟨r, hr_mem, rfl, 0, le_refl _, by simp at hv_eq; rw [hv_eq]; exact DerivesIn'.refl _⟩
    | cons x p' =>
      simp at hu_eq; obtain ⟨hx, _⟩ := hu_eq; exfalso
      have := h_target x (by rw [hv_eq]; simp)
      rw [← hx] at this; obtain ⟨t, ht⟩ := this; simp at ht
  | succ n' ih =>
    have h' := h
    clear h'
    cases h with | step hprod hrest =>
    obtain ⟨r, hr_mem, hr_rew⟩ := hprod
    rw [ContextFreeRule.rewrites_iff] at hr_rew
    obtain ⟨p, q, hu_eq, hv_eq⟩ := hr_rew
    cases p with
    | nil =>
      simp at hu_eq; obtain ⟨hA, hq⟩ := hu_eq; subst hq; subst hA
      exact ⟨r, hr_mem, rfl, n' + 1, by omega, by simp at hv_eq; rwa [hv_eq] at hrest⟩
    | cons x p' =>
      simp at hu_eq; obtain ⟨hx, hγ'⟩ := hu_eq
      have hrest' : DerivesIn' g (n' + 1)
        (Symbol.nonterminal A :: (p' ++ r.output ++ q)) t_target := by
        rw [hv_eq, ← hx] at hrest; simpa using hrest
      obtain ⟨r', hr'_mem, hr'_input, m, hm, hm_deriv⟩ :=
        ih hrest' h_target
      refine ⟨r', hr'_mem, hr'_input, m + 1, by omega, ?_⟩
      refine DerivesIn'.step ?_ hm_deriv
      rw [hγ']
      refine (?_ : g.Produces (p' ++ Symbol.nonterminal r.input :: q) (p' ++ r.output ++ q)).append_left r'.output
      refine ⟨r, hr_mem, ?_⟩
      convert ContextFreeRule.rewrites_of_exists_parts r p' q using 1
      simp

/--
[toPDA_simulates](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/CFGtoPDA.lean)
-/
@[path]
private lemma toPDA_simulates
  {T : Type u_pda}
  {g : ContextFreeGrammar T} :
-- imply
  ∀ (n : ℕ) (γ : List (Symbol T g.NT)) (w : List T) (extra : List (Option (Symbol T g.NT))), DerivesIn' g n γ (w.map Symbol.terminal) → (toPDA g).Reaches (QState.loop, w, γ.map some ++ extra) (QState.loop, [], extra) := by
-- proof
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih_n =>
    intro γ
    induction γ with
    | nil =>
      intro w extra h
      have ⟨_, hw⟩ := derivesIn'_nil_inv h
      cases w with
      | nil => simp; exact Relation.ReflTransGen.refl
      | cons _ _ => simp at hw
    | cons s γ' ih_γ =>
      intro w extra h
      cases s with
      | terminal t =>
        obtain ⟨w', hw_eq, hw'_deriv⟩ := derivesIn'_cons_terminal h
        cases w with
        | nil => simp at hw_eq
        | cons t' w'' =>
          simp at hw_eq; obtain ⟨ht, hw'⟩ := hw_eq; subst ht
          rw [← hw'] at hw'_deriv
          simp only [List.map_cons]
          exact (toPDA_pop_terminal (T := T) (g := g) (t := t') (i_input := w'')
            (s_stack := γ'.map some ++ extra)).trans (ih_γ w'' extra hw'_deriv)
      | nonterminal A =>
        cases n with
        | zero =>
          exfalso; have := derivesIn'_zero_eq h
          cases w with | nil => simp at this | cons _ _ => simp at this
        | succ n' =>
          have h_target : ∀ s ∈ (w.map (Symbol.terminal (N := g.NT))),
            ∃ t, s = Symbol.terminal t := by simp
          obtain ⟨r, hr_mem, hr_input, m, hm, hm_deriv⟩ :=
            leftmost_step_n (n := n') h h_target
          simp only [List.map_cons]
          apply Relation.ReflTransGen.trans
          ·
            subst hr_input
            exact toPDA_apply_rule (r := r) (i_input := w)
              (s_stack := γ'.map some ++ extra) (h_r := hr_mem)
          ·
            have hmap : (r.output.map some ++ (List.map some γ' ++ extra)) =
                ((r.output ++ γ').map some ++ extra) := by
              simp [List.map_append]
            rw [hmap]
            exact ih_n m (by omega) (r.output ++ γ') w extra hm_deriv

/--
[derives_cons_same](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/CFGtoPDA.lean)
-/
@[path]
private lemma derives_cons_same
  {T : Type u_pda}
  {g : ContextFreeGrammar T}
  {s : Symbol T g.NT}
  {γ δ : List (Symbol T g.NT)}
-- given
  (h : g.Derives γ δ) :
-- imply
  g.Derives (s :: γ) (s :: δ) := by
-- proof
  have h' := h
  clear h'
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact ih.trans (Relation.ReflTransGen.single (hstep.append_left [s]))

/--
[no_step_from_accept](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/CFGtoPDA.lean)
-/
@[path]
private lemma no_step_from_accept
  {T : Type u_pda}
  {g : ContextFreeGrammar T}
  {w' : List T}
  {s_stk' : List (Option (Symbol T g.NT))}
  {cfg'}
-- given
  (h : (toPDA g).Step (QState.accept, w', s_stk') cfg') :
-- imply
  False := by
-- proof
  generalize hc : (QState.accept, w', s_stk') = c at h
  cases h with
  | mk q q' a pop push inp stk'' hmem =>
    simp only [Prod.mk.injEq] at hc
    obtain ⟨hq, _, _⟩ := hc; subst hq
    cases pop with
    | some _ => cases a with | some _ => simp [toPDA] at hmem | none => simp [toPDA] at hmem
    | none => cases a with | some _ => simp [toPDA] at hmem | none => simp [toPDA] at hmem

/--
[reaches_from_accept](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/CFGtoPDA.lean)
-/
@[path]
private lemma reaches_from_accept
  {T : Type u_pda}
  {g : ContextFreeGrammar T}
  {w' : List T}
  {s_stk' : List (Option (Symbol T g.NT))}
  {cfg'}
-- given
  (h : (toPDA g).Reaches (QState.accept, w', s_stk') cfg') :
-- imply
  cfg' = (QState.accept, w', s_stk') := by
-- proof
  have h' := h
  clear h'
  induction h with
  | refl => rfl
  | tail _ hs ih => subst ih; exact absurd hs no_step_from_accept

/--
[StepCount.to_reaches](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/CFGtoPDA.lean)
-/
@[path]
private lemma StepCount_to_reaches_path
  {T : Type u_pda}
  {M : PDA T σ γ₁}
  {n c_1 c_2}
-- given
  (h : StepCount M n c_1 c_2) :
-- imply
  M.Reaches c_1 c_2 := by
-- proof
  have h' := h
  clear h'
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | step hs _ ih => exact Relation.ReflTransGen.head hs ih

/--
[StepCount.snoc](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/CFGtoPDA.lean)
-/
@[path]
private lemma StepCount_snoc_path
  {T : Type u_pda}
  {M : PDA T σ γ₁}
  {n : ℕ}
  {c_1 c_2 c_3 : PDA.Config (α := T) (σ := σ) (γ := γ₁)}
-- given
  (h_0 : StepCount M n c_1 c_2)
  (h_1 : M.Step c_2 c_3) :
-- imply
  StepCount M (n + 1) c_1 c_3 := by
-- proof
  have h' := h_0
  clear h'
  induction h_0 with
  | refl => exact StepCount.step h_1 (StepCount.refl _)
  | step hs _ ih => rw [Nat.add_right_comm]; exact StepCount.step hs (ih h_1)

/--
[stepCount_of_reaches](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/CFGtoPDA.lean)
-/
@[path]
private lemma stepCount_of_reaches
  {T : Type u_pda}
  {M : PDA T σ γ₁}
  {c_1 c_2 : PDA.Config (α := T) (σ := σ) (γ := γ₁)}
-- given
  (h : M.Reaches c_1 c_2) :
-- imply
  ∃ n, StepCount M n c_1 c_2 := by
-- proof
  have h' := h
  clear h'
  induction h with
  | refl => exact ⟨0, StepCount.refl _⟩
  | tail _ hs ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, StepCount_snoc_path hn hs⟩

/--
[step_inv_aux](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/CFGtoPDA.lean)
-/
@[path]
private lemma step_inv_aux
  {T : Type u_pda}
  {g : ContextFreeGrammar T}
  {q_src : QState T g.NT}
  {w_src : List T}
  {s_stk_src : List (Option (Symbol T g.NT))}
  {cfg'}
-- given
  (h : (toPDA g).Step (q_src, w_src, s_stk_src) cfg') :
-- imply
  ∃ (q' : QState T g.NT) (a : Option T) (pop push : Option (Option (Symbol T g.NT))) (inp : List T) (stk : List (Option (Symbol T g.NT))), w_src = a.toList ++ inp ∧ s_stk_src = pop.toList ++ stk ∧ cfg' = (q', inp, push.toList ++ stk) ∧ (q', push) ∈ (toPDA g).step q_src a pop := by
-- proof
  generalize hc : (q_src, w_src, s_stk_src) = c at h
  cases h with
  | mk q q' a pop push inp stk hmem =>
    simp only [Prod.mk.injEq] at hc
    obtain ⟨hq, hinp, h_stk⟩ := hc; subst hq
    exact ⟨q', a, pop, push, inp, stk, hinp, h_stk, rfl, hmem⟩

/--
[pushing_stepCount_split](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/CFGtoPDA.lean)
-/
@[path]
private lemma pushing_stepCount_split
  {T : Type u_pda}
  {g : ContextFreeGrammar T}
  {n : ℕ}
  {L : List (Symbol T g.NT)}
  {w_arg : List T}
  {s_stk_arg : List (Option (Symbol T g.NT))}
  {cfg'}
-- given
  (h : StepCount (toPDA g) n (QState.pushing L, w_arg, s_stk_arg) cfg')
  (h_n : n ≥ L.length + 1) :
-- imply
  StepCount (toPDA g) (n - (L.length + 1)) (QState.loop, w_arg, L.reverse.map some ++ s_stk_arg) cfg' := by
-- proof
  have h' := h
  clear h'
  induction L generalizing n s_stk_arg with
  | nil =>
    simp only [List.length_nil, Nat.zero_add, List.reverse_nil, List.map_nil, List.nil_append]
    have h' := h
    clear h'
    cases h with
    | refl => omega
    | step hs hrest =>
      simp only [Nat.add_sub_cancel]
      obtain ⟨q', a, pop, push, inp, stk, hw, hs_stk, hcfg, hmem⟩ := step_inv_aux hs
      cases pop with
      | some _ =>
        simp [Option.toList] at hs_stk
        obtain ⟨_, _⟩ := hs_stk
        cases a with | some _ => simp [toPDA] at hmem | none => simp [toPDA] at hmem
      | none =>
        simp [Option.toList] at hs_stk hw; subst hs_stk; subst hw
        cases a with
        | some _ => simp [toPDA] at hmem
        | none =>
          simp [toPDA] at hmem
          obtain ⟨hq', hpush⟩ := hmem; subst hq'
          cases push with
          | none => simp [Option.toList] at hcfg; rwa [hcfg] at hrest
          | some _ => simp at hpush
  | cons s rest ih =>
    cases n with
    | zero => simp at h_n
    | succ n' =>
      cases h with
      | step hs hrest =>
        obtain ⟨q', a, pop, push, inp, stk, hw, hs_stk, hcfg, hmem⟩ := step_inv_aux hs
        cases pop with
        | some _ =>
          simp [Option.toList] at hs_stk
          obtain ⟨_, _⟩ := hs_stk
          cases a with | some _ => simp [toPDA] at hmem | none => simp [toPDA] at hmem
        | none =>
          simp [Option.toList] at hs_stk hw; subst hs_stk; subst hw
          cases a with
          | some _ => simp [toPDA] at hmem
          | none =>
            simp [toPDA] at hmem
            obtain ⟨hq', hpush⟩ := hmem; subst hq'
            cases push with
            | none => simp at hpush
            | some p =>
              simp at hpush; subst hpush
              simp [Option.toList] at hcfg
              rw [hcfg] at hrest
              have hnn : n' ≥ rest.length + 1 := by simp [List.length_cons] at h_n; omega
              have := ih (n := n') (s_stk_arg := some s :: s_stk_arg) hrest hnn
              simp only [List.length_cons, List.reverse_cons, List.map_append,
                List.map_cons, List.map_nil, List.append_assoc, List.singleton_append]
              convert this using 1; omega

/--
[pushing_needs_steps](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/CFGtoPDA.lean)
-/
@[path]
private lemma pushing_needs_steps
  {T : Type u_pda}
  {g : ContextFreeGrammar T}
  {k : ℕ}
  {L : List (Symbol T g.NT)}
  {w_arg : List T}
  {s_stk_arg : List (Option (Symbol T g.NT))}
  {cfg'}
-- given
  (h : StepCount (toPDA g) k (QState.pushing L, w_arg, s_stk_arg) cfg')
  (h_k : k < L.length + 1) :
-- imply
  ∃ L', cfg'.1 = QState.pushing L' := by
-- proof
  induction k generalizing L w_arg s_stk_arg with
  | zero =>
    have h' := h
    clear h'
    cases h with | refl => exact ⟨L, rfl⟩
  | succ k' ih_k =>
    have h' := h
    clear h'
    cases h with
    | step hs hrest =>
      cases L with
      | nil => simp at h_k
      | cons s rest_L =>
        obtain ⟨q', a, pop, push, inp, stk, hw, hs_stk, hcfg, hmem⟩ := step_inv_aux hs
        cases pop with
        | some _ =>
          simp [Option.toList] at hs_stk
          obtain ⟨_, _⟩ := hs_stk
          cases a with | some _ => simp [toPDA] at hmem | none => simp [toPDA] at hmem
        | none =>
          simp [Option.toList] at hs_stk hw; subst hs_stk; subst hw
          cases a with
          | some _ => simp [toPDA] at hmem
          | none =>
            simp [toPDA] at hmem
            obtain ⟨hq', hpush⟩ := hmem; subst hq'
            cases push with
            | none => simp at hpush
            | some p =>
              simp at hpush; subst hpush
              simp [Option.toList] at hcfg
              rw [hcfg] at hrest
              exact ih_k (L := rest_L) hrest (by simp at h_k ⊢; omega)

/--
[backward_sim_n](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/CFGtoPDA.lean)
-/
@[path]
private lemma backward_sim_n
  {T : Type u_pda}
  {g : ContextFreeGrammar T} :
-- imply
  ∀ (n : ℕ) (γ : List (Symbol T g.NT)) (w : List T), StepCount (toPDA g) n (QState.loop, w, γ.map some ++ [none]) (QState.loop, [], [none]) → g.Derives γ (w.map Symbol.terminal) := by
-- proof
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro γ w h
    cases γ with
    | nil =>
      simp only [List.map_nil, List.nil_append] at h
      cases h with
      | refl => simp; exact Relation.ReflTransGen.refl
      | step hs hrest =>
        exfalso
        obtain ⟨q', a, pop, push, inp, stk, hw, hs_stk, hcfg, hmem⟩ := step_inv_aux hs
        cases pop with
        | none =>
          simp [Option.toList] at hs_stk; subst hs_stk
          cases a with
          | some _ => simp [toPDA] at hmem
          | none => simp [toPDA] at hmem
        | some p =>
          simp [Option.toList] at hs_stk
          obtain ⟨hp, h_stk_eq⟩ := hs_stk; subst hp; subst h_stk_eq
          simp [Option.toList] at hw; subst hw
          cases a with
          | some _ => simp [toPDA] at hmem
          | none =>
            simp [toPDA] at hmem
            obtain ⟨hq', hpush⟩ := hmem; subst hq'
            cases push with
            | some _ => simp at hpush
            | none =>
              simp [Option.toList] at hcfg; rw [hcfg] at hrest
              have := StepCount_to_reaches_path hrest
              have := reaches_from_accept this
              simp at this
    | cons sym γ' =>
      simp only [List.map_cons, List.cons_append] at h
      cases h with
      | @step n' c1 c2 c3 hs hrest =>
        obtain ⟨q', a, pop, push, inp, stk, hw, hs_stk, hcfg, hmem⟩ := step_inv_aux hs
        cases pop with
        | none =>
          simp [Option.toList] at hs_stk; subst hs_stk
          cases a with
          | some _ => simp [toPDA] at hmem
          | none => simp [toPDA] at hmem
        | some p =>
          simp [Option.toList] at hs_stk
          obtain ⟨hp, h_stk_eq⟩ := hs_stk; subst hp; subst h_stk_eq
          cases sym with
          | terminal t =>
            simp [Option.toList] at hw
            cases a with
            | none => simp [toPDA] at hmem
            | some a_val =>
              simp [toPDA] at hmem
              obtain ⟨ha, hq', hpush⟩ := hmem; subst ha; subst hq'
              cases push with
              | some _ => simp at hpush
              | none =>
                simp [Option.toList] at hcfg hw
                rw [hcfg] at hrest; subst hw
                have ih_result := ih _ (by omega) γ' _ hrest
                simp only [List.map_cons]
                exact derives_cons_same (s := Symbol.terminal a_val) ih_result
          | nonterminal A =>
            simp [Option.toList] at hw
            cases a with
            | some _ => simp [toPDA] at hmem
            | none =>
              simp [toPDA] at hmem
              obtain ⟨r, hr_mem, hr_input, hq', hpush_eq⟩ := hmem
              subst hq'; subst hr_input
              cases push with
              | some _ => simp at hpush_eq
              | none =>
                simp [Option.toList] at hcfg hw; subst hw
                rw [hcfg] at hrest
                obtain h_lt | h_le := lt_or_ge n' (r.output.reverse.length + 1)
                ·
                  exfalso
                  have := pushing_needs_steps (k := n')
                    (L := r.output.reverse) (w_arg := w)
                    (s_stk_arg := γ'.map some ++ [none])
                    (cfg' := (QState.loop, [], [none]))
                    hrest h_lt
                  obtain ⟨L', hL'⟩ := this
                  simp at hL'
                ·
                  have hsplit := pushing_stepCount_split (n := n')
                    (L := r.output.reverse) (w_arg := w)
                    (s_stk_arg := γ'.map some ++ [none])
                    (cfg' := (QState.loop, [], [none]))
                    hrest h_le
                  simp only [List.reverse_reverse] at hsplit
                  have hmap : r.output.map some ++ (γ'.map some ++ [none]) =
                      (r.output ++ γ').map some ++ [none] := by simp [List.map_append]
                  rw [hmap] at hsplit
                  have ih_result := ih _ (Nat.lt_of_lt_of_le (by omega) (Nat.le_refl (n' + 1))) (r.output ++ γ') w hsplit
                  refine Relation.ReflTransGen.trans ?_ ih_result
                  exact Relation.ReflTransGen.single ⟨r, hr_mem, ContextFreeRule.Rewrites.head γ'⟩
/--
[stack_invariant_step](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/CFGtoPDA.lean)
-/
@[path]
private lemma stack_invariant_step
  {T : Type u_pda}
  {g : ContextFreeGrammar T}
  {c_1 c_2 : PDA.Config (α := T) (σ := QState T g.NT) (γ := Option (Symbol T g.NT))}
  {L : List (Symbol T g.NT)}
-- given
  (h_s : (toPDA g).Step c_1 c_2)
  (h_stk : c_1.2.2 = L.map some ++ [none])
  (h_na1 : c_1.1 ≠ QState.accept)
  (h_na2 : c_2.1 ≠ QState.accept)
  (h_ns1 : c_1.1 ≠ QState.start) :
-- imply
  ∃ L' : List (Symbol T g.NT), c_2.2.2 = L'.map some ++ [none] := by
-- proof
  generalize hc : c_1 = cc at h_s
  cases h_s with
  | mk q q' a pop push inp stk hmem =>
    subst hc
    cases pop with
    | none =>
      simp [Option.toList] at h_stk
      cases push with
      | none => exact ⟨L, by simp [Option.toList, h_stk]⟩
      | some pv =>
        simp [Option.toList]
        cases q with
        | start => exact absurd rfl h_ns1
        | loop => cases a with | some _ => simp [toPDA] at hmem | none => simp [toPDA] at hmem
        | pushing Lp =>
          cases Lp with
          | nil => cases a with | some _ => simp [toPDA] at hmem | none => simp [toPDA] at hmem
          | cons sp rp =>
            cases a with
            | some _ => simp [toPDA] at hmem
            | none =>
              simp [toPDA] at hmem
              obtain ⟨_, hpv⟩ := hmem; subst hpv
              exact ⟨sp :: L, by simp [h_stk, List.map_cons, List.cons_append]⟩
        | accept => exact absurd rfl h_na1
    | some p =>
      simp [Option.toList] at h_stk
      cases L with
      | nil =>
        simp at h_stk; obtain ⟨hp, hs⟩ := h_stk; subst hp; subst hs
        cases q with
        | loop => cases a with
          | some _ => simp [toPDA] at hmem
          | none => simp [toPDA] at hmem; obtain ⟨hq', _⟩ := hmem; subst hq'; exact absurd rfl h_na2
        | start => exact absurd rfl h_ns1
        | pushing Lp => cases Lp with
          | nil => cases a with | some _ => simp [toPDA] at hmem | none => simp [toPDA] at hmem
          | cons _ _ => cases a with | some _ => simp [toPDA] at hmem | none => simp [toPDA] at hmem
        | accept => exact absurd rfl h_na1
      | cons sL L' =>
        simp at h_stk; obtain ⟨hp, hs⟩ := h_stk; subst hp
        cases push with
        | none => exact ⟨L', by simp [Option.toList, hs]⟩
        | some pv =>
          simp [Option.toList]
          cases q with
          | loop =>
            cases sL with
            | terminal t => cases a with
              | none => simp [toPDA] at hmem
              | some _ => simp [toPDA] at hmem
            | nonterminal B => cases a with
              | some _ => simp [toPDA] at hmem
              | none => simp [toPDA] at hmem
          | start => exact absurd rfl h_ns1
          | pushing Lp => cases Lp with
            | nil => cases a with | some _ => simp [toPDA] at hmem | none => simp [toPDA] at hmem
            | cons _ _ => cases a with | some _ => simp [toPDA] at hmem | none => simp [toPDA] at hmem
          | accept => exact absurd rfl h_na1

/--
[no_target_start](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/CFGtoPDA.lean)
-/
@[path]
private lemma no_target_start
  {T : Type u_pda}
  {g : ContextFreeGrammar T}
  {c_1 c_2 : PDA.Config (α := T) (σ := QState T g.NT) (γ := Option (Symbol T g.NT))}
-- given
  (h : (toPDA g).Step c_1 c_2) :
-- imply
  c_2.1 ≠ QState.start := by
-- proof
  intro hq'
  obtain ⟨q_src, w_src, stk_src⟩ := c_1
  obtain ⟨q', a, pop, push, inp, stk, hw, hs_stk, hcfg, hmem⟩ := step_inv_aux h
  rw [hcfg] at hq'
  simp at hq'
  subst hq'
  cases q_src with
  | start =>
    cases a <;> cases pop <;> simp [toPDA] at hmem
  | accept =>
    cases a <;> cases pop <;> simp [toPDA] at hmem
  | loop =>
    cases a with
    | none =>
      cases pop with
      | none => simp [toPDA] at hmem
      | some pv =>
        cases pv with
        | none => simp [toPDA] at hmem
        | some sym =>
          cases sym with
          | terminal t => simp [toPDA] at hmem
          | nonterminal A => simp [toPDA] at hmem
    | some t =>
      cases pop with
      | none => simp [toPDA] at hmem
      | some pv =>
        cases pv with
        | none => simp [toPDA] at hmem
        | some sym =>
          cases sym with
          | terminal t2 => simp [toPDA] at hmem
          | nonterminal A2 => simp [toPDA] at hmem
  | pushing Lp =>
    cases Lp with
    | nil =>
      cases a <;> cases pop <;> simp [toPDA] at hmem
    | cons s rest =>
      cases a <;> cases pop <;> simp [toPDA] at hmem

/--
[stack_invariant_reaches](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/CFGtoPDA.lean)
-/
@[path]
private lemma stack_invariant_reaches
  {T : Type u_pda}
  {g : ContextFreeGrammar T}
  {c_1 c_2 : PDA.Config (α := T) (σ := QState T g.NT) (γ := Option (Symbol T g.NT))}
  {L : List (Symbol T g.NT)}
-- given
  (h : (toPDA g).Reaches c_1 c_2)
  (h_stk : c_1.2.2 = L.map some ++ [none])
  (h_na2 : c_2.1 ≠ QState.accept)
  (h_ns1 : c_1.1 ≠ QState.start) :
-- imply
  ∃ L' : List (Symbol T g.NT), c_2.2.2 = L'.map some ++ [none] := by
-- proof
  have h' := h
  clear h'
  induction h with
  | refl => exact ⟨L, h_stk⟩
  | @tail a_cfg b_cfg hs_prefix hs_last ih_step =>
    obtain ha_acc | h_not := Classical.em (a_cfg.1 = QState.accept)
    ·
      obtain ⟨q_a, w_a, stk_a⟩ := a_cfg; simp at ha_acc; subst ha_acc
      exact absurd hs_last no_step_from_accept
    ·
      obtain ⟨L', hL'⟩ := ih_step h_not
      refine stack_invariant_step hs_last hL' h_not h_na2 ?_
      intro heq
      cases Relation.ReflTransGen.cases_tail hs_prefix with
      | inl h_eq => rw [h_eq] at heq; exact h_ns1 heq
      | inr h_ex =>
        obtain ⟨mid, _, hmid_step⟩ := h_ex
        exact no_target_start hmid_step heq

/--
[toPDA_language_backward_aux](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/CFGtoPDA.lean)
-/
@[path]
private lemma toPDA_language_backward_aux
  {T : Type u_pda}
  {g : ContextFreeGrammar T}
  {w : List T}
  {s_stk : List (Option (Symbol T g.NT))} :
-- imply
  (CFGtoPDA.toPDA g).Reaches (CFGtoPDA.QState.start, w, []) (CFGtoPDA.QState.accept, [], s_stk) → g.Derives [Symbol.nonterminal g.initial] (w.map Symbol.terminal) := by
-- proof
  intro hreach
  cases Relation.ReflTransGen.cases_head hreach with
  | inl heq => simp at heq
  | inr hex =>
    obtain ⟨mid1, hstep1, hrest1⟩ := hex
    obtain ⟨q1', a1, pop1, push1, inp1, stk1, hw1, hs1, hcfg1, hmem1⟩ := step_inv_aux hstep1
    cases pop1 with
    | some _ => simp [Option.toList] at hs1
    | none =>
      simp [Option.toList] at hs1 hw1; subst hs1; subst hw1
      cases a1 with
      | some _ => simp [toPDA] at hmem1
      | none =>
        simp [toPDA] at hmem1
        obtain ⟨hq1', hpush1⟩ := hmem1; subst hq1'
        cases push1 with
        | none => simp at hpush1
        | some p1 =>
          simp at hpush1; subst hpush1
          simp [Option.toList] at hcfg1
          rw [hcfg1] at hrest1
          cases Relation.ReflTransGen.cases_tail hrest1 with
          | inl heq => simp at heq
          | inr hex2 =>
            obtain ⟨mid2, hrest2, hstep2⟩ := hex2
            generalize hc_acc : (QState.accept, ([] : List T), s_stk) = cfg_acc at hstep2
            cases hstep2 with
            | mk q2 q2' a2 pop2 push2 inp2 stk2 hmem2 =>
              simp only [Prod.mk.injEq] at hc_acc
              obtain ⟨hq2_acc, hinp2, h_stk2_eq⟩ := hc_acc; subst hq2_acc
              cases pop2 with
              | none =>
                simp [Option.toList] at *
                cases q2 with
                | start => cases a2 <;> simp [toPDA] at hmem2
                | accept => cases a2 <;> simp [toPDA] at hmem2
                | loop => cases a2 <;> simp [toPDA] at hmem2
                | pushing Lp =>
                  cases Lp with
                  | nil => cases a2 <;> simp [toPDA] at hmem2
                  | cons _ _ => cases a2 <;> simp [toPDA] at hmem2
              | some p2 =>
                simp [Option.toList] at *
                cases q2 with
                | start => cases a2 <;> simp [toPDA] at hmem2
                | accept => cases a2 <;> simp [toPDA] at hmem2
                | pushing Lp2 =>
                  cases Lp2 with
                  | nil => cases a2 <;> simp [toPDA] at hmem2
                  | cons _ _ => cases a2 <;> simp [toPDA] at hmem2
                | loop =>
                  cases p2 with
                  | some ss2 =>
                    cases ss2 with
                    | terminal t2 => cases a2 with
                      | none => simp [toPDA] at hmem2
                      | some _ => simp [toPDA] at hmem2
                    | nonterminal B2 => cases a2 with
                      | some _ => simp [toPDA] at hmem2
                      | none => simp [toPDA] at hmem2
                  | none =>
                    cases a2 with
                    | some _ => simp [toPDA] at hmem2
                    | none =>
                      simp [toPDA] at hmem2
                      subst hmem2
                      simp at hinp2 h_stk2_eq hrest2
                      subst hinp2; subst h_stk2_eq
                      have hgood := stack_invariant_reaches (L := []) (h := hrest2)
                        (h_stk := by simp)
                        (h_na2 := by simp)
                        (h_ns1 := by simp)
                      obtain ⟨L', hL'⟩ := hgood
                      simp at hL'
                      cases L' with
                      | nil =>
                        simp at hL'; subst hL'
                        obtain ⟨m, hm⟩ := stepCount_of_reaches hrest2
                        have hm_ge : m ≥ 2 := by
                          by_contra hlt
                          have hlt' : m < 2 := by omega
                          have := pushing_needs_steps (k := m)
                            (L := [Symbol.nonterminal g.initial])
                            (w_arg := inp1) (s_stk_arg := [none]) (cfg' := (QState.loop, [], [none]))
                            hm hlt'
                          obtain ⟨L', hL''⟩ := this
                          simp at hL''
                        have hsplit := pushing_stepCount_split (n := m)
                          (L := [Symbol.nonterminal g.initial]) (w_arg := inp1)
                          (s_stk_arg := [none])
                          (cfg' := (QState.loop, [], [none]))
                          hm hm_ge
                        simp only [List.length_cons, List.length_nil, List.reverse_cons,
                          List.reverse_nil, List.nil_append, List.map_cons, List.map_nil,
                          List.singleton_append] at hsplit
                        exact backward_sim_n (m - 2) [Symbol.nonterminal g.initial] inp1 hsplit
                      | cons _ _ => simp at hL'

/--
[toPDA_language_backward](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/CFGtoPDA.lean)
-/
@[path]
private lemma toPDA_language_backward
  {T : Type u_pda}
  {g : ContextFreeGrammar T}
  {w : List T} :
-- imply
  (toPDA g).Accepts w → g.Derives [Symbol.nonterminal g.initial] (w.map Symbol.terminal) := by
-- proof
  intro ⟨q, hq, stk, hreach⟩
  simp [toPDA] at hq; subst hq
  exact toPDA_language_backward_aux (T := T) (g := g) (w := w) (s_stk := stk) hreach

/--
[toPDA_language](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/CFGtoPDA.lean)
-/
@[path]
private lemma toPDA_language
  {T : Type u_pda}
  {g : ContextFreeGrammar T} :
-- imply
  (CFGtoPDA.toPDA g).language = g.language := by
-- proof
  ext w
  simp only [PDA.language, PDA.Accepts, ContextFreeGrammar.mem_language_iff]
  constructor
  ·
    exact toPDA_language_backward (g := g) (w := w)
  ·
    intro hderiv
    obtain ⟨n, hn⟩ := derives_to_derivesIn' hderiv
    refine ⟨QState.accept, Set.mem_singleton _, [], ?_⟩
    apply Relation.ReflTransGen.head
    ·
      have h := PDA.Step.mk (M := toPDA g) QState.start
        (QState.pushing [Symbol.nonterminal g.initial])
        (none : Option T) (none : Option (Option (Symbol T g.NT)))
        (some none) w [] (by simp [toPDA])
      simpa [toPDA, Option.toList] using h
    apply Relation.ReflTransGen.trans
    · exact toPDA_push_list (L := [Symbol.nonterminal g.initial]) (i_input := w) (s_stack := [none])
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons,
      List.map_nil, List.singleton_append]
    apply Relation.ReflTransGen.trans
    ·
      have := @toPDA_simulates T g n [Symbol.nonterminal g.initial] w [none] hn
      simpa [List.map, PDA.Reaches] using this
    apply Relation.ReflTransGen.single
    ·
      have h := PDA.Step.mk (M := toPDA g) QState.loop QState.accept
        (none : Option T) (some (none : Option (Symbol T g.NT))) none [] []
        (by simp [toPDA])
      simpa [toPDA, Option.toList] using h

/--
[cfg_to_pda](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/CFGtoPDA.lean)
-/
@[path]
private lemma main
  {T : Type u_pda}
  {A : Language T}
-- given
  (h : ContextFree.IsContextFree A) :
-- imply
  IsPDARecognizable A := by
-- proof
  obtain ⟨g, rfl⟩ := h
  exact ⟨_, _, toPDA g, toPDA_language (g := g)⟩


/--
[toPDA_push_list](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/CFGtoPDA.lean)
-/
public abbrev CFGtoPDA.toPDA_push_list
  {T : Type u_pda}
  {g : ContextFreeGrammar T}
  {L : List (Symbol T g.NT)}
  {input : List T}
  {stack : List (Option (Symbol T g.NT))} :
-- imply
  (toPDA g).Reaches (QState.pushing L, input, stack) (QState.loop, input, L.reverse.map some ++ stack) :=
-- proof
  _root_.toPDA_push_list (T := T) (g := g) (L := L) (i_input := input) (s_stack := stack)

/--
[toPDA_pop_terminal](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/CFGtoPDA.lean)
-/
public abbrev CFGtoPDA.toPDA_pop_terminal
  {T : Type u_pda}
  {g : ContextFreeGrammar T}
  {t : T}
  {input : List T}
  {stack : List (Option (Symbol T g.NT))} :
-- imply
  (toPDA g).Reaches (QState.loop, t :: input, some (Symbol.terminal t) :: stack) (QState.loop, input, stack) :=
-- proof
  _root_.toPDA_pop_terminal (T := T) (g := g) (t := t) (i_input := input) (s_stack := stack)

/--
[toPDA_apply_rule](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/CFGtoPDA.lean)
-/
public abbrev CFGtoPDA.toPDA_apply_rule
  {T : Type u_pda}
  {g : ContextFreeGrammar T}
  {r : ContextFreeRule T g.NT}
  {input : List T}
  {stack : List (Option (Symbol T g.NT))}
-- given
  (hr : r ∈ g.rules) :
-- imply
  (toPDA g).Reaches (QState.loop, input, some (Symbol.nonterminal r.input) :: stack) (QState.loop, input, r.output.map some ++ stack) :=
-- proof
  _root_.toPDA_apply_rule (T := T) (g := g) (r := r) (i_input := input) (s_stack := stack) (h_r := hr)

/--
[derivesIn'_zero_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/CFGtoPDA.lean)
-/
public abbrev CFGtoPDA.derivesIn'_zero_eq
  {T : Type u_pda}
  {g : ContextFreeGrammar T}
  {γ δ : List (Symbol T g.NT)}
-- given
  (h : DerivesIn' g 0 γ δ) :
-- imply
  γ = δ :=
-- proof
  _root_.derivesIn'_zero_eq (T := T) (g := g) (γ := γ) (δ := δ) (h := h)

/--
[derivesIn'_snoc](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/CFGtoPDA.lean)
-/
public abbrev CFGtoPDA.derivesIn'_snoc
  {T : Type u_pda}
  {g : ContextFreeGrammar T}
  {n : ℕ}
  {γ mid δ : List (Symbol T g.NT)}
-- given
  (h : DerivesIn' g n γ mid)
  (hp : g.Produces mid δ) :
-- imply
  DerivesIn' g (n + 1) γ δ :=
-- proof
  _root_.derivesIn'_snoc (T := T) (g := g) (n := n) (γ := γ) (m_mid := mid) (δ := δ) (h := h) (h_p := hp)

/--
[derives_to_derivesIn'](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/CFGtoPDA.lean)
-/
public abbrev CFGtoPDA.derives_to_derivesIn'
  {T : Type u_pda}
  {g : ContextFreeGrammar T}
  {γ δ : List (Symbol T g.NT)}
-- given
  (h : g.Derives γ δ) :
-- imply
  ∃ n, DerivesIn' g n γ δ :=
-- proof
  _root_.derives_to_derivesIn' (T := T) (g := g) (γ := γ) (δ := δ) (h := h)

/--
[produces_cons_terminal](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/CFGtoPDA.lean)
-/
public abbrev CFGtoPDA.produces_cons_terminal
  {T : Type u_pda}
  {g : ContextFreeGrammar T}
  {t : T}
  {γ' δ : List (Symbol T g.NT)}
-- given
  (h : g.Produces (Symbol.terminal t :: γ') δ) :
-- imply
  ∃ δ', δ = Symbol.terminal t :: δ' ∧ g.Produces γ' δ' :=
-- proof
  _root_.produces_cons_terminal (T := T) (g := g) (t := t) (γ' := γ') (δ := δ) (h := h)


/--
[derivesIn'_cons_terminal](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/CFGtoPDA.lean)
-/
public abbrev CFGtoPDA.derivesIn'_cons_terminal
  {T : Type u_pda}
  {g : ContextFreeGrammar T}
  {n : ℕ}
  {t : T}
  {γ' δ : List (Symbol T g.NT)}
-- given
  (h : DerivesIn' g n (Symbol.terminal t :: γ') δ) :
-- imply
  ∃ δ', δ = Symbol.terminal t :: δ' ∧ DerivesIn' g n γ' δ' :=
-- proof
  _root_.derivesIn'_cons_terminal (T := T) (g := g) (n := n) (t := t) (γ' := γ') (δ := δ) (h := h)

/--
[derivesIn'_nil_inv](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/CFGtoPDA.lean)
-/
public abbrev CFGtoPDA.derivesIn'_nil_inv
  {T : Type u_pda}
  {g : ContextFreeGrammar T}
  {n : ℕ}
  {δ : List (Symbol T g.NT)}
-- given
  (h : DerivesIn' g n ([] : List (Symbol T g.NT)) δ) :
-- imply
  n = 0 ∧ δ = [] :=
-- proof
  _root_.derivesIn'_nil_inv (T := T) (g := g) (n := n) (δ := δ) (h := h)

/--
[leftmost_step_n](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/CFGtoPDA.lean)
-/
public abbrev CFGtoPDA.leftmost_step_n
  {T : Type u_pda}
  {g : ContextFreeGrammar T}
  {n : ℕ}
  {A : g.NT}
  {γ' target : List (Symbol T g.NT)}
-- given
  (h : DerivesIn' g (n + 1) (Symbol.nonterminal A :: γ') target)
  (h_target : ∀ s ∈ target, ∃ t, s = Symbol.terminal t) :
-- imply
  ∃ r ∈ g.rules, r.input = A ∧ ∃ m, m ≤ n ∧ DerivesIn' g m (r.output ++ γ') target :=
-- proof
  _root_.leftmost_step_n (T := T) (g := g) (n := n) (A := A) (γ' := γ') (t_target := target) (h := h) (h_target := h_target)

/--
[toPDA_simulates](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/CFGtoPDA.lean)
-/
public abbrev CFGtoPDA.toPDA_simulates
  {T : Type u_pda}
  {g : ContextFreeGrammar T} :
-- imply
  ∀ (n : ℕ) (γ : List (Symbol T g.NT)) (w : List T) (extra : List (Option (Symbol T g.NT))), DerivesIn' g n γ (w.map Symbol.terminal) → (toPDA g).Reaches (QState.loop, w, γ.map some ++ extra) (QState.loop, [], extra) :=
-- proof
  _root_.toPDA_simulates (T := T) (g := g)

/--
[derives_cons_same](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/CFGtoPDA.lean)
-/
public abbrev CFGtoPDA.derives_cons_same
  {T : Type u_pda}
  {g : ContextFreeGrammar T}
  {s : Symbol T g.NT}
  {γ δ : List (Symbol T g.NT)}
-- given
  (h : g.Derives γ δ) :
-- imply
  g.Derives (s :: γ) (s :: δ) :=
-- proof
  _root_.derives_cons_same (T := T) (g := g) (s := s) (γ := γ) (δ := δ) (h := h)

/--
[no_step_from_accept](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/CFGtoPDA.lean)
-/
public abbrev CFGtoPDA.no_step_from_accept
  {T : Type u_pda}
  {g : ContextFreeGrammar T}
  {w' : List T}
  {stk' : List (Option (Symbol T g.NT))}
  {cfg'}
-- given
  (h : (toPDA g).Step (QState.accept, w', stk') cfg') :
-- imply
  False :=
-- proof
  _root_.no_step_from_accept (T := T) (g := g) (w' := w') (s_stk' := stk') (cfg' := cfg') (h := h)

/--
[reaches_from_accept](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/CFGtoPDA.lean)
-/
public abbrev CFGtoPDA.reaches_from_accept
  {T : Type u_pda}
  {g : ContextFreeGrammar T}
  {w' : List T}
  {stk' : List (Option (Symbol T g.NT))}
  {cfg'}
-- given
  (h : (toPDA g).Reaches (QState.accept, w', stk') cfg') :
-- imply
  cfg' = (QState.accept, w', stk') :=
-- proof
  _root_.reaches_from_accept (T := T) (g := g) (w' := w') (s_stk' := stk') (cfg' := cfg') (h := h)


/--
[StepCount.to_reaches](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/CFGtoPDA.lean)
-/
public abbrev CFGtoPDA.StepCount.to_reaches
  {T : Type u_pda}
  {_ : ContextFreeGrammar T}
  {M : PDA T σ γ₁}
  {n c_1 c_2}
-- given
  (h : StepCount M n c_1 c_2) :
-- imply
  M.Reaches c_1 c_2 :=
-- proof
  _root_.StepCount_to_reaches_path (T := T) (M := M) (n := n) (c_1 := c_1) (c_2 := c_2) (h := h)

/--
[StepCount.snoc](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/CFGtoPDA.lean)
-/
public abbrev CFGtoPDA.StepCount.snoc
  {T : Type u_pda}
  {_ : ContextFreeGrammar T}
  {M : PDA T σ γ₁}
  {n : ℕ}
  {c_1 c_2 c_3 : PDA.Config (α := T) (σ := σ) (γ := γ₁)}
-- given
  (h_0 : StepCount M n c_1 c_2)
  (h1 : M.Step c_2 c_3) :
-- imply
  StepCount M (n + 1) c_1 c_3 :=
-- proof
  _root_.StepCount_snoc_path (T := T) (M := M) (n := n) (c_1 := c_1) (c_2 := c_2) (c_3 := c_3) (h_0 := h_0) (h_1 := h1)

/--
[stepCount_of_reaches](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/CFGtoPDA.lean)
-/
public abbrev CFGtoPDA.stepCount_of_reaches
  {T : Type u_pda}
  {_ : ContextFreeGrammar T}
  {M : PDA T σ γ₁}
  {c_1 c_2 : PDA.Config (α := T) (σ := σ) (γ := γ₁)}
-- given
  (h : M.Reaches c_1 c_2) :
-- imply
  ∃ n, StepCount M n c_1 c_2 :=
-- proof
  _root_.stepCount_of_reaches (T := T) (M := M) (c_1 := c_1) (c_2 := c_2) (h := h)

/--
[step_inv_aux](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/CFGtoPDA.lean)
-/
public abbrev CFGtoPDA.step_inv_aux
  {T : Type u_pda}
  {g : ContextFreeGrammar T}
  {q_src : QState T g.NT}
  {w_src : List T}
  {s_stk_src : List (Option (Symbol T g.NT))}
  {cfg'}
-- given
  (h : (toPDA g).Step (q_src, w_src, s_stk_src) cfg') :
-- imply
  ∃ (q' : QState T g.NT) (a : Option T) (pop push : Option (Option (Symbol T g.NT))) (inp : List T) (stk : List (Option (Symbol T g.NT))), w_src = a.toList ++ inp ∧ s_stk_src = pop.toList ++ stk ∧ cfg' = (q', inp, push.toList ++ stk) ∧ (q', push) ∈ (toPDA g).step q_src a pop :=
-- proof
  _root_.step_inv_aux (T := T) (g := g) (q_src := q_src) (w_src := w_src) (s_stk_src := s_stk_src) (cfg' := cfg') (h := h)

/--
[pushing_stepCount_split](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/CFGtoPDA.lean)
-/
public abbrev CFGtoPDA.pushing_stepCount_split
  {T : Type u_pda}
  {g : ContextFreeGrammar T}
  {n : ℕ}
  {L : List (Symbol T g.NT)}
  {w_arg : List T}
  {stk_arg : List (Option (Symbol T g.NT))}
  {cfg'}
-- given
  (h : StepCount (toPDA g) n (QState.pushing L, w_arg, stk_arg) cfg')
  (hn : n ≥ L.length + 1) :
-- imply
  StepCount (toPDA g) (n - (L.length + 1)) (QState.loop, w_arg, L.reverse.map some ++ stk_arg) cfg' :=
-- proof
  _root_.pushing_stepCount_split (T := T) (g := g) (n := n) (L := L) (w_arg := w_arg) (s_stk_arg := stk_arg) (cfg' := cfg') (h := h) (h_n := hn)

/--
[pushing_needs_steps](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/CFGtoPDA.lean)
-/
public abbrev CFGtoPDA.pushing_needs_steps
  {T : Type u_pda}
  {g : ContextFreeGrammar T}
  {k : ℕ}
  {L : List (Symbol T g.NT)}
  {w_arg : List T}
  {stk_arg : List (Option (Symbol T g.NT))}
  {cfg'}
-- given
  (h : StepCount (toPDA g) k (QState.pushing L, w_arg, stk_arg) cfg')
  (h_k : k < L.length + 1) :
-- imply
  ∃ L', cfg'.1 = QState.pushing L' :=
-- proof
  _root_.pushing_needs_steps (T := T) (g := g) (k := k) (L := L) (w_arg := w_arg) (s_stk_arg := stk_arg) (cfg' := cfg') (h := h) (h_k := h_k)

/--
[backward_sim_n](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/CFGtoPDA.lean)
-/
public abbrev CFGtoPDA.backward_sim_n
  {T : Type u_pda}
  {g : ContextFreeGrammar T} :
-- imply
  ∀ (n : ℕ) (γ : List (Symbol T g.NT)) (w : List T), StepCount (toPDA g) n (QState.loop, w, γ.map some ++ [none]) (QState.loop, [], [none]) → g.Derives γ (w.map Symbol.terminal) :=
-- proof
  _root_.backward_sim_n (T := T) (g := g)


/--
[stack_invariant_step](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/CFGtoPDA.lean)
-/
public abbrev CFGtoPDA.stack_invariant_step
  {T : Type u_pda}
  {g : ContextFreeGrammar T}
  {c_1 c_2 : PDA.Config (α := T) (σ := QState T g.NT) (γ := Option (Symbol T g.NT))}
  {L : List (Symbol T g.NT)}
-- given
  (hs : (toPDA g).Step c_1 c_2)
  (h_stk : c_1.2.2 = L.map some ++ [none])
  (h_na1 : c_1.1 ≠ QState.accept)
  (h_na2 : c_2.1 ≠ QState.accept)
  (h_ns1 : c_1.1 ≠ QState.start) :
-- imply
  ∃ L' : List (Symbol T g.NT), c_2.2.2 = L'.map some ++ [none] :=
-- proof
  _root_.stack_invariant_step (T := T) (g := g) (c_1 := c_1) (c_2 := c_2) (L := L) (h_s := hs) (h_stk := h_stk) (h_na1 := h_na1) (h_na2 := h_na2) (h_ns1 := h_ns1)

/--
[no_target_start](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/CFGtoPDA.lean)
-/
public abbrev CFGtoPDA.no_target_start
  {T : Type u_pda}
  {g : ContextFreeGrammar T}
  {c_1 c_2 : PDA.Config (α := T) (σ := QState T g.NT) (γ := Option (Symbol T g.NT))}
-- given
  (h : (toPDA g).Step c_1 c_2) :
-- imply
  c_2.1 ≠ QState.start :=
-- proof
  _root_.no_target_start (T := T) (g := g) (c_1 := c_1) (c_2 := c_2) (h := h)

/--
[stack_invariant_reaches](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/CFGtoPDA.lean)
-/
public abbrev CFGtoPDA.stack_invariant_reaches
  {T : Type u_pda}
  {g : ContextFreeGrammar T}
  {c_1 c_2 : PDA.Config (α := T) (σ := QState T g.NT) (γ := Option (Symbol T g.NT))}
  {L : List (Symbol T g.NT)}
-- given
  (h : (toPDA g).Reaches c_1 c_2)
  (h_stk : c_1.2.2 = L.map some ++ [none])
  (h_na1 : c_1.1 ≠ QState.accept)
  (h_na2 : c_2.1 ≠ QState.accept)
  (h_ns1 : c_1.1 ≠ QState.start) :
-- imply
  ∃ L' : List (Symbol T g.NT), c_2.2.2 = L'.map some ++ [none] :=
-- proof
  (fun _ : c_1.1 ≠ QState.accept => _root_.stack_invariant_reaches (T := T) (g := g) (c_1 := c_1) (c_2 := c_2) (L := L) (h := h) (h_stk := h_stk) (h_na2 := h_na2) (h_ns1 := h_ns1)) h_na1

/--
[toPDA_language_backward_aux](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/CFGtoPDA.lean)
-/
public abbrev CFGtoPDA.toPDA_language_backward_aux
  {T : Type u_pda}
  {g : ContextFreeGrammar T}
  {w : List T}
  {stk : List (Option (Symbol T g.NT))} :
-- imply
  (CFGtoPDA.toPDA g).Reaches (CFGtoPDA.QState.start, w, []) (CFGtoPDA.QState.accept, [], stk) → g.Derives [Symbol.nonterminal g.initial] (w.map Symbol.terminal) :=
-- proof
  _root_.toPDA_language_backward_aux (T := T) (g := g) (w := w) (s_stk := stk)

/--
[toPDA_language_backward](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/CFGtoPDA.lean)
-/
public abbrev CFGtoPDA.toPDA_language_backward
  {T : Type u_pda}
  {g : ContextFreeGrammar T}
  {w : List T} :
-- imply
  (toPDA g).Accepts w → g.Derives [Symbol.nonterminal g.initial] (w.map Symbol.terminal) :=
-- proof
  _root_.toPDA_language_backward (T := T) (g := g) (w := w)

/--
[toPDA_language](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/CFGtoPDA.lean)
-/
public abbrev CFGtoPDA.toPDA_language
  {T : Type u_pda}
  {g : ContextFreeGrammar T} :
-- imply
  (CFGtoPDA.toPDA g).language = g.language :=
-- proof
  _root_.toPDA_language (T := T) (g := g)

/--
[cfg_to_pda](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/CFGtoPDA.lean)
-/
public abbrev CFGtoPDA.cfg_to_pda
  {T : Type u_pda}
  {_ : ContextFreeGrammar T}
  {A : Language T}
-- given
  (h : ContextFree.IsContextFree A) :
-- imply
  IsPDARecognizable A :=
-- proof
  _root_.main (T := T) (A := A) (h := h)


-- created on 2026-10-23
-- updated on 2026-12-25
