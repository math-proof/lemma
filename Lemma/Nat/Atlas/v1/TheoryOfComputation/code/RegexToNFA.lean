import Mathlib
import Initialize.Tactic.Attr.Basic
import Def.v1.Atlas.TheoryOfComputation.code.RegularLanguages
import Lemma.Nat.Atlas.v1.TheoryOfComputation.code.RegularLanguages
open Computability Language Nat


/--
[foldl_sink](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/RegexToNFA.lean)
-/
@[path]
private lemma main
  [DecidableEq α]
  {a₀ : α}
  {l : List α} :
-- imply
  List.foldl (fun (s : Fin 3) (c : α) => if s = 0 ∧ c = a₀ then 1 else 2) 2 l = 2 := by
-- proof
  induction l with
  | nil => rfl
  | cons _ _ ih =>
    simp only [List.foldl_cons, show ¬((2 : Fin 3) = 0) by omega, false_and, ↓reduceIte]
    exact ih

/--
[foldl_bool_sink](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/RegexToNFA.lean)
-/
@[path]
private lemma foldl_bool_sink
  {l : List α} :
-- imply
  List.foldl (fun (_ : Bool) (_ : α) => false) false l = false := by
-- proof
  induction l with | nil => rfl | cons _ _ ih => exact ih

/--
[isRegular_empty](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/RegexToNFA.lean)
-/
@[path]
private lemma isRegular_empty :
-- imply
  (0 : Language α).IsRegular := by
-- proof
  refine ⟨Unit, inferInstance, ⟨fun _ _ => (), (), ∅⟩, ?_⟩
  ext w; constructor
  ·
    intro h; exfalso; rw [DFA.mem_accepts] at h; exact absurd h (Set.notMem_empty _)
  ·
    intro h; exfalso; exact absurd h (by change w ∉ (∅ : Set _); exact Set.notMem_empty _)

/--
[isRegular_epsilon](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/RegexToNFA.lean)
-/
@[path]
private lemma isRegular_epsilon :
-- imply
  (1 : Language α).IsRegular := by
-- proof
  refine ⟨Bool, inferInstance, ⟨fun _ _ => false, true, {true}⟩, ?_⟩
  ext w; rw [DFA.mem_accepts]; simp only [Set.mem_singleton_iff, DFA.eval, DFA.evalFrom]
  rw [Language.mem_one]
  constructor
  ·
    intro h; cases w with
    | nil => rfl
    | cons a t =>
      exfalso; simp only [List.foldl_cons] at h
      rw [foldl_bool_sink] at h; exact Bool.false_ne_true h
  ·
    rintro rfl
    rfl

/--
[isRegular_char](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/RegexToNFA.lean)
-/
@[path]
private lemma isRegular_char
  [DecidableEq α]
  {a₀ : α} :
-- imply
  ({[a₀]} : Language α).IsRegular := by
-- proof
  let step : Fin 3 → α → Fin 3 := fun s a => if s = 0 ∧ a = a₀ then 1 else 2
  refine ⟨Fin 3, inferInstance, ⟨step, 0, {1}⟩, ?_⟩
  ext w
  simp only [DFA.mem_accepts, Set.mem_singleton_iff, DFA.eval, DFA.evalFrom]
  constructor
  ·
    intro h; cases w with
    | nil => simp only [List.foldl_nil] at h; omega
    | cons b t =>
      simp only [List.foldl_cons, step] at h
      split_ifs at h with hba
      ·
        obtain ⟨-, rfl⟩ := hba
        cases t with
        | nil => rfl
        | cons d u =>
          exfalso
          simp only [List.foldl_cons, show ¬((1 : Fin 3) = 0) by omega,
            false_and, ↓reduceIte] at h
          rw [main] at h; omega
      ·
        exfalso; rw [main] at h; omega
  ·
    intro h
    rw [h]
    show List.foldl step (step 0 a₀) [] = 1
    simp [step]

/--
[regex_language_isRegular](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/RegexToNFA.lean)
-/
@[path]
private lemma regex_language_isRegular
  [DecidableEq α]
  {R : RegularExpression α} :
-- imply
  R.matches'.IsRegular := by
-- proof
  induction R with
  | zero => exact isRegular_empty
  | epsilon => exact isRegular_epsilon
  | char a => exact isRegular_char (a₀ := a)
  | plus P Q ihP ihQ =>
    simp only [RegularExpression.matches']
    exact ihP.add ihQ
  | comp P Q ihP ihQ =>
    simp only [RegularExpression.matches']
    exact RegularLanguages.regular_concat ihP ihQ
  | star P ihP =>
    simp only [RegularExpression.matches']
    exact RegularLanguages.regular_star ihP


-- created on 2026-10-23
-- updated on 2027-01-01
