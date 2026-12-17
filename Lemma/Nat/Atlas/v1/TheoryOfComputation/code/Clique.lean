module
public import Def.v1.Atlas.TheoryOfComputation.code.Clique.Part6
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option linter.dupNamespace false
open ThreeSATToClique SimpleGraph TuringMachine NPCompleteness ThreeSATComplete


/--
[Literal.IsContradictory.symm'](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/Clique.lean)
-/
@[path]
private lemma main
  {l₁ l₂ : Literal}
-- given
  (h : l₁.IsContradictory l₂) :
-- imply
  l₂.IsContradictory l₁ :=
-- proof
  ⟨h.1.symm, fun h' => h.2 h'.symm⟩

/--
[contradictory_not_both_true](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/Clique.lean)
-/
@[path]
private lemma contradictory_not_both_true_path
  {l₁ l₂ : Literal}
  {σ : ℕ → Bool}
-- given
  (h₀ : l₁.IsContradictory l₂)
  (h₁ : l₁.eval σ = true)
  (h₂ : l₂.eval σ = true) :
-- imply
  False := by
-- proof
  obtain ⟨hvar, hpol⟩ := h₀
  cases hl₁ : l₁.pol <;> cases hl₂ : l₂.pol <;>
    simp [Literal.eval, hl₁, hl₂] at h₁ h₂ <;> simp_all

/--
[ThreeClause.trueLitPos_spec](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/Clique.lean)
-/
@[path]
private lemma trueLitPos_spec_path
  {σ : ℕ → Bool}
  {c : ThreeClause}
-- given
  (h : c.isSatBy σ) :
-- imply
  (c.literalAt (c.trueLitPos σ h)).eval σ = true :=
-- proof
  h.choose_spec

/--
[satisfyingClique_card](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/Clique.lean)
-/
@[path]
private lemma satisfyingClique_card_path
  {φ : ThreeCNF}
  {σ : ℕ → Bool}
-- given
  (h : ∀ i : Fin φ.length, (φ.get i).isSatBy σ) :
-- imply
  (satisfyingClique φ σ h).card = φ.length := by
-- proof
  simp only [satisfyingClique]
  rw [Finset.card_image_of_injective]
  ·
    simp [Finset.card_univ, Fintype.card_fin]
  ·
    intro i₁ i₂ h
    exact (Prod.ext_iff.mp h).1

/--
[satisfyingClique_isClique](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/Clique.lean)
-/
@[path]
private lemma satisfyingClique_isClique_path
  {φ : ThreeCNF}
  {σ : ℕ → Bool}
-- given
  (h : ∀ i : Fin φ.length, (φ.get i).isSatBy σ) :
-- imply
  (reductionGraph φ).IsClique (satisfyingClique φ σ h : Set _) := by
-- proof
  rw [SimpleGraph.isClique_iff]
  intro v₁ hv₁ v₂ hv₂ hne
  simp only [satisfyingClique, Finset.coe_image, Finset.coe_univ, Set.image_univ,
    Set.mem_range] at hv₁ hv₂
  obtain ⟨i₁, rfl⟩ := hv₁
  obtain ⟨i₂, rfl⟩ := hv₂
  refine ⟨hne, ?_, ?_⟩
  ·
    intro heq
    exact hne (by rw [show i₁ = i₂ from heq])
  ·
    intro hc
    exact contradictory_not_both_true_path hc
      (trueLitPos_spec_path (σ := σ) (c := φ.get i₁) (h i₁))
      (trueLitPos_spec_path (σ := σ) (c := φ.get i₂) (h i₂))

/--
[satisfiable_imp_clique](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/Clique.lean)
-/
@[path]
private lemma satisfiable_imp_clique_path
  {φ : ThreeCNF}
-- given
  (h : φ.IsSatisfiable) :
-- imply
  ∃ s : Finset (Fin φ.length × Fin 3), (reductionGraph φ).IsNClique φ.length s := by
-- proof
  obtain ⟨σ, hσ⟩ := h
  exact ⟨satisfyingClique φ σ hσ,
    ⟨satisfyingClique_isClique_path (φ := φ) (σ := σ) hσ,
      satisfyingClique_card_path (φ := φ) (σ := σ) hσ⟩⟩

/--
[clique_imp_satisfiable](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/Clique.lean)
-/
@[path]
private lemma clique_imp_satisfiable_path
  {φ : ThreeCNF}
  {s : Finset (Fin φ.length × Fin 3)}
-- given
  (h : (reductionGraph φ).IsNClique φ.length s) :
-- imply
  φ.IsSatisfiable := by
-- proof
  classical
  obtain ⟨hcl, hcard⟩ := h
  have hcovers : s.image Prod.fst = Finset.univ := by
    apply Finset.eq_univ_of_card
    have : (s.image Prod.fst).card = φ.length := by
      conv_rhs => rw [← hcard]
      apply Finset.card_image_of_injOn
      intro ⟨i₁, j₁⟩ hi₁ ⟨i₂, j₂⟩ hi₂ heq
      simp only at heq
      by_contra hne
      exact (hcl (Finset.mem_coe.mpr hi₁) (Finset.mem_coe.mpr hi₂) hne).2.1 heq
    rw [this, Fintype.card_fin]
  have hnode : ∀ i : Fin φ.length, ∃ j : Fin 3, (i, j) ∈ s := by
    intro i
    have : i ∈ s.image Prod.fst := hcovers ▸ Finset.mem_univ _
    obtain ⟨⟨i', j⟩, hmem, rfl⟩ := Finset.mem_image.mp this
    exact ⟨j, hmem⟩
  let σ (v : ℕ) : Bool :=
    if ∃ node ∈ s, ((φ.get node.1).literalAt node.2).varIdx = v ∧
      ((φ.get node.1).literalAt node.2).pol = Polarity.pos then true else false
  refine ⟨σ, fun i => ?_⟩
  obtain ⟨j, hj⟩ := hnode i
  refine ⟨j, ?_⟩
  simp only [Literal.eval]
  cases hpol : ((φ.get i).literalAt j).pol
  ·
    simp only [σ]
    rw [ite_eq_left]
    exact ⟨(i, j), hj, rfl, hpol⟩
  ·
    simp only [σ, Bool.not_eq_true']
    rw [ite_eq_right]
    push Not
    intro ⟨i', j'⟩ hmem' hvar hpol'
    if heq : (i, j) = (i', j') then
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      rw [hpol] at hpol'
      exact absurd hpol' (by decide)
    else
      exfalso
      apply (hcl (Finset.mem_coe.mpr hj) (Finset.mem_coe.mpr hmem') heq).2.2
      exact ⟨hvar.symm, by rw [hpol, hpol']; decide⟩

/--
[reduction_correct](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/Clique.lean)
-/
@[path]
private lemma reduction_correct_path
  {φ : ThreeCNF} :
-- imply
  φ.IsSatisfiable ↔ ∃ s : Finset (Fin φ.length × Fin 3), (reductionGraph φ).IsNClique φ.length s := by
-- proof
  constructor
  · exact satisfiable_imp_clique_path (φ := φ)
  ·
    rintro ⟨s, hs⟩
    exact clique_imp_satisfiable_path (φ := φ) (s := s) hs

/--
[threeSATToCliqueEnc_default](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/Clique.lean)
-/
@[path]
private lemma threeSATToCliqueEnc_default_path
  {w : List SATCliqueSymbol}
-- given
  (h : ¬∃ φ : ThreeCNF, w = [.sat φ]) :
-- imply
  threeSATToCliqueEnc w = [] := by
-- proof
  cases w with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil =>
      cases a with
      | sat φ => exact absurd ⟨φ, rfl⟩ h
      | clique _ => rfl
    | cons b t' =>
      simp only [threeSATToCliqueEnc]

/--
[nil_not_mem_CLIQUEEnc](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/Clique.lean)
-/
@[path]
private lemma nil_not_mem_CLIQUEEnc_path :
-- imply
  ([] : List SATCliqueSymbol) ∉ CLIQUEEnc := by
-- proof
  intro ⟨φ, heq, _⟩
  exact absurd heq (List.cons_ne_nil _ _).symm

/--
[reduction_enc_correct](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/Clique.lean)
-/
@[path]
private lemma reduction_enc_correct_path
  {φ : ThreeCNF} :
-- imply
  [SATCliqueSymbol.sat φ] ∈ ThreeSATEnc ↔ threeSATToCliqueEnc [.sat φ] ∈ CLIQUEEnc := by
-- proof
  constructor
  ·
    rintro ⟨φ', hφ'eq, hsat⟩
    have hφeq : φ' = φ := (SATCliqueSymbol.sat.inj (List.cons.inj hφ'eq).1).symm
    subst φ'
    exact ⟨_, rfl, (reduction_correct_path (φ := φ)).mp hsat⟩
  ·
    rintro ⟨φ', heq, hclique⟩
    have hφeq : φ' = φ := (SATCliqueSymbol.clique.inj (List.cons.inj heq).1).symm
    subst φ'
    exact ⟨_, rfl, (reduction_correct_path (φ := φ)).mpr ⟨_, hclique.choose_spec⟩⟩

/--
[threeSATToCliqueEnc_correct](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/Clique.lean)
-/
@[path]
private lemma threeSATToCliqueEnc_correct_path
  {w : List SATCliqueSymbol} :
-- imply
  w ∈ ThreeSATEnc ↔ threeSATToCliqueEnc w ∈ CLIQUEEnc := by
-- proof
  constructor
  ·
    rintro ⟨φ, rfl, hsat⟩
    exact (reduction_enc_correct_path (φ := φ)).mp ⟨φ, rfl, hsat⟩
  ·
    intro hmem
    if h : ∃ φ : ThreeCNF, w = [.sat φ] then
      obtain ⟨φ, rfl⟩ := h
      exact (reduction_enc_correct_path (φ := φ)).mpr hmem
    else
      exfalso
      rw [threeSATToCliqueEnc_default_path h] at hmem
      exact nil_not_mem_CLIQUEEnc_path hmem


public abbrev ThreeSATToClique.Literal.IsContradictory.symm'
  {l₁ l₂ : Literal}
-- given
  (h : l₁.IsContradictory l₂) :
-- imply
  l₂.IsContradictory l₁ :=
-- proof
  main h

public abbrev ThreeSATToClique.contradictory_not_both_true
  {l₁ l₂ : Literal}
  {σ : ℕ → Bool}
-- given
  (hc : l₁.IsContradictory l₂)
  (h₁ : l₁.eval σ = true)
  (h₂ : l₂.eval σ = true) :
-- imply
  False :=
-- proof
  contradictory_not_both_true_path hc h₁ h₂

public abbrev ThreeSATToClique.ThreeClause.trueLitPos_spec
  {σ : ℕ → Bool}
  {c : ThreeClause}
-- given
  (hsat : c.isSatBy σ) :
-- imply
  (c.literalAt (c.trueLitPos σ hsat)).eval σ = true :=
-- proof
  trueLitPos_spec_path (σ := σ) (c := c) hsat

public abbrev ThreeSATToClique.satisfyingClique_card
  {φ : ThreeCNF}
  {σ : ℕ → Bool}
-- given
  (hsat : ∀ i : Fin φ.length, (φ.get i).isSatBy σ) :
-- imply
  (satisfyingClique φ σ hsat).card = φ.length :=
-- proof
  satisfyingClique_card_path (φ := φ) (σ := σ) hsat

public abbrev ThreeSATToClique.satisfyingClique_isClique
  {φ : ThreeCNF}
  {σ : ℕ → Bool}
-- given
  (hsat : ∀ i : Fin φ.length, (φ.get i).isSatBy σ) :
-- imply
  (reductionGraph φ).IsClique (satisfyingClique φ σ hsat : Set _) :=
-- proof
  satisfyingClique_isClique_path (φ := φ) (σ := σ) hsat

public abbrev ThreeSATToClique.satisfiable_imp_clique
  {φ : ThreeCNF}
-- given
  (hsat : φ.IsSatisfiable) :
-- imply
  ∃ s : Finset (Fin φ.length × Fin 3), (reductionGraph φ).IsNClique φ.length s :=
-- proof
  satisfiable_imp_clique_path (φ := φ) hsat

public abbrev ThreeSATToClique.clique_imp_satisfiable
  {φ : ThreeCNF}
  {s : Finset (Fin φ.length × Fin 3)}
-- given
  (hclique : (reductionGraph φ).IsNClique φ.length s) :
-- imply
  φ.IsSatisfiable :=
-- proof
  clique_imp_satisfiable_path (φ := φ) (s := s) hclique

public abbrev ThreeSATToClique.reduction_correct
  {φ : ThreeCNF} :
-- imply
  φ.IsSatisfiable ↔ ∃ s : Finset (Fin φ.length × Fin 3), (reductionGraph φ).IsNClique φ.length s :=
-- proof
  reduction_correct_path (φ := φ)

public abbrev CliqueReduction.CliqueReduction.threeSATToCliqueEnc_default
  {w : List SATCliqueSymbol}
-- given
  (hw : ¬∃ φ : ThreeCNF, w = [.sat φ]) :
-- imply
  threeSATToCliqueEnc w = [] :=
-- proof
  threeSATToCliqueEnc_default_path (w := w) hw

public abbrev CliqueReduction.CliqueReduction.nil_not_mem_CLIQUEEnc :
-- imply
  ([] : List SATCliqueSymbol) ∉ CLIQUEEnc :=
-- proof
  nil_not_mem_CLIQUEEnc_path

public abbrev CliqueReduction.CliqueReduction.reduction_enc_correct
  {φ : ThreeCNF} :
-- imply
  [SATCliqueSymbol.sat φ] ∈ ThreeSATEnc ↔ threeSATToCliqueEnc [.sat φ] ∈ CLIQUEEnc :=
-- proof
  reduction_enc_correct_path (φ := φ)

public abbrev CliqueReduction.CliqueReduction.threeSATToCliqueEnc_correct
  {w : List SATCliqueSymbol} :
-- imply
  w ∈ ThreeSATEnc ↔ threeSATToCliqueEnc w ∈ CLIQUEEnc :=
-- proof
  threeSATToCliqueEnc_correct_path (w := w)

/- The reduction function `threeSATToCliqueEnc` is computable in polynomial
time; this is the time-complexity content of the `3SAT ≤_P CLIQUE` reduction. -/

-- created on 2026-10-23
-- updated on 2026-12-17
