module
public import Def.v1.Atlas.TheoryOfComputation.code.SharpSATCoNPHard.Part2
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open NPCompleteness NPCompleteness.BoolFormula TuringMachine


/--
[BoolFormula.eval_eq_of_agree_on_vars](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/SharpSATCoNPHard.lean)
-/
@[path]
private lemma eval_eq_of_agree_on_vars
  {φ : BoolFormula}
-- given
  (h : ∀ i ∈ φ.vars, σ₁ i = σ₂ i) :
-- imply
  φ.eval σ₁ = φ.eval σ₂ := by
-- proof
  induction φ with
  | var n =>
    simp only [eval]
    exact h n (Finset.mem_singleton.mpr rfl)
  | trueConst => rfl
  | falseConst => rfl
  | not ψ ih =>
    simp only [eval]
    congr 1
    exact ih (fun i hi => h i (by simp [vars]; exact hi))
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [eval]
    congr 1
    · exact ih₁ (fun i hi => h i (by simp [vars]; left; exact hi))
    · exact ih₂ (fun i hi => h i (by simp [vars]; right; exact hi))
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [eval]
    congr 1
    · exact ih₁ (fun i hi => h i (by simp [vars]; left; exact hi))
    · exact ih₂ (fun i hi => h i (by simp [vars]; right; exact hi))

/--
[BoolFormula.countSat_eq_zero_of_not_satisfiable](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/SharpSATCoNPHard.lean)
-/
@[path]
private lemma countSat_eq_zero_of_not_satisfiable
  {φ : BoolFormula}
-- given
  (h : ¬φ.Satisfiable) :
-- imply
  φ.countSat = 0 := by
-- proof
  unfold countSat
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro σ _ heval
  exact h ⟨fun i => if h : i ∈ φ.vars then σ ⟨i, h⟩ else false, heval⟩

/--
[BoolFormula.not_satisfiable_of_countSat_eq_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/SharpSATCoNPHard.lean)
-/
@[path]
private lemma not_satisfiable_of_countSat_eq_zero
  {φ : BoolFormula}
-- given
  (h₀ : φ.countSat = 0) :
-- imply
  ¬φ.Satisfiable := by
-- proof
  intro ⟨σ, hσ⟩
  unfold countSat at h₀
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h₀
  let σ' : φ.vars → Bool := fun ⟨i, _⟩ => σ i
  have hfalse := h₀ (Finset.mem_univ σ')
  simp only [Bool.not_eq_true] at hfalse
  have hagree : ∀ i ∈ φ.vars,
    (fun j => if hj : j ∈ φ.vars then σ' ⟨j, hj⟩ else false) i = σ i := by
    intro i hi
    simp [hi, σ']
  rw [_root_.eval_eq_of_agree_on_vars hagree] at hfalse
  rw [hσ] at hfalse
  exact Bool.noConfusion hfalse

/--
[PolyReducible.compl_left](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/SharpSATCoNPHard.lean)
-/
@[path]
private lemma compl_left
  {A B : Set (List Γ)}
-- given
  (h : PolyReducible Aᶜ B) :
-- imply
  PolyReducible A Bᶜ := by
-- proof
  obtain ⟨f, hf_poly, hf_red⟩ := h
  exact ⟨f, hf_poly, fun w => by
    simp only [Set.mem_compl_iff]
    constructor
    ·
      intro hw hfB
      exact ((hf_red w).mpr hfB) hw
    ·
      intro hfnB
      by_contra hwnA
      exact hfnB ((hf_red w).mp hwnA)⟩

/--
[BoolFormula.not_satisfiable_falseConst](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/SharpSATCoNPHard.lean)
-/
@[path]
private lemma not_satisfiable_falseConst :
-- imply
  ¬BoolFormula.falseConst.Satisfiable := by
-- proof
  intro ⟨σ, hσ⟩
  simp [eval] at hσ

/--
[BoolFormula.countSat_falseConst](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/SharpSATCoNPHard.lean)
-/
@[path]
private lemma countSat_falseConst :
-- imply
  BoolFormula.falseConst.countSat = 0 :=
-- proof
  _root_.countSat_eq_zero_of_not_satisfiable _root_.not_satisfiable_falseConst

/--
[unsatToSharpSAT_correct](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/SharpSATCoNPHard.lean)
-/
@[path]
private lemma main
  {e : SharpSATEncoding} :
-- imply
  ∀ w : List BoolFormula, w ∈ SATLangᶜ ↔ unsatToSharpSAT e w ∈ SharpSATLang e := by
-- proof
  intro w
  simp only [Set.mem_compl_iff, SATLang, Set.mem_ofPred_eq,
    SharpSATLang, Set.mem_ofPred_eq, unsatToSharpSAT]
  constructor
  ·
    intro hw
    push Not at hw
    match w with
    | [φ] =>
      exact ⟨φ, 0, e.decode_encode (φ, 0),
        (_root_.countSat_eq_zero_of_not_satisfiable (hw φ rfl)).symm⟩
    | [] =>
      exact ⟨BoolFormula.falseConst, 0, e.decode_encode (BoolFormula.falseConst, 0),
        _root_.countSat_falseConst.symm⟩
    | a :: b :: rest =>
      exact ⟨BoolFormula.falseConst, 0, e.decode_encode (BoolFormula.falseConst, 0),
        _root_.countSat_falseConst.symm⟩
  ·
    intro ⟨φ', k, hdec, hk⟩
    push Not
    intro ψ hw_eq
    subst hw_eq
    simp only at hdec
    have hdec0 := e.decode_encode (ψ, 0)
    rw [hdec0] at hdec
    have hinj := Option.some_injective _ hdec
    have hφ'_eq : φ' = ψ := ((Prod.ext_iff.mp hinj).1).symm
    have hk_eq : k = 0 := ((Prod.ext_iff.mp hinj).2).symm
    subst hφ'_eq; subst hk_eq
    exact _root_.not_satisfiable_of_countSat_eq_zero (by omega)
-- The reduction function unsatToSharpSAT is computable in polynomial time:
-- encoding ⟨φ, 0⟩ from φ takes polynomial work in |φ|.

public abbrev NPCompleteness.BoolFormula.eval_eq_of_agree_on_vars
  {φ : BoolFormula}
-- given
  (h : ∀ i ∈ φ.vars, σ₁ i = σ₂ i) :
-- imply
  φ.eval σ₁ = φ.eval σ₂ :=
-- proof
  _root_.eval_eq_of_agree_on_vars h

public abbrev NPCompleteness.BoolFormula.countSat_eq_zero_of_not_satisfiable
  {φ : BoolFormula}
-- given
  (hunsat : ¬φ.Satisfiable) :
-- imply
  φ.countSat = 0 :=
-- proof
  _root_.countSat_eq_zero_of_not_satisfiable hunsat

public abbrev NPCompleteness.BoolFormula.not_satisfiable_of_countSat_eq_zero
  {φ : BoolFormula}
-- given
  (hcount : φ.countSat = 0) :
-- imply
  ¬φ.Satisfiable :=
-- proof
  _root_.not_satisfiable_of_countSat_eq_zero hcount

public abbrev NPCompleteness.PolyReducible.compl_left
  {Γ : Type}
  {A B : Set (List Γ)}
-- given
  (h : PolyReducible Aᶜ B) :
-- imply
  PolyReducible A Bᶜ :=
-- proof
  _root_.compl_left h

public abbrev NPCompleteness.BoolFormula.not_satisfiable_falseConst :
-- imply
  ¬BoolFormula.falseConst.Satisfiable :=
-- proof
  _root_.not_satisfiable_falseConst

public abbrev NPCompleteness.BoolFormula.countSat_falseConst :
-- imply
  BoolFormula.falseConst.countSat = 0 :=
-- proof
  _root_.countSat_falseConst

public abbrev NPCompleteness.unsatToSharpSAT_correct
  {enc : SharpSATEncoding} :
-- imply
  ∀ w : List BoolFormula, w ∈ SATLangᶜ ↔ unsatToSharpSAT enc w ∈ SharpSATLang enc :=
-- proof
  main (e := enc)


-- created on 2026-10-23
-- updated on 2026-12-16
