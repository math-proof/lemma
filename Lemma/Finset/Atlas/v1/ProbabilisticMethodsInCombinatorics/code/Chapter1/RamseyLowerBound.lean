module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.ProbabilisticMethodsInCombinatorics.code.Chapter1.RamseyLowerBound
open RamseyLowerBound
open Finset Fintype
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[card_edge](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProbabilisticMethodsInCombinatorics/code/Chapter1/RamseyLowerBound.lean)
-/
@[path]
private lemma main
  {n : ℕ} :
-- imply
  Fintype.card (Edge n) = n.choose 2 := by
-- proof
  rw [Sym2.card_subtype_not_diag, Fintype.card_fin]


/--
[card_edge](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProbabilisticMethodsInCombinatorics/code/Chapter1/RamseyLowerBound.lean)
-/
public abbrev RamseyLowerBound.card_edge := @_root_.main


/--
[card_offDiag_sym2](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProbabilisticMethodsInCombinatorics/code/Chapter1/RamseyLowerBound.lean)
-/
@[path]
private lemma card_offDiag_sym2_path
  [DecidableEq α]
  {S : Finset α} :
-- imply
  (S.sym2.filter (fun e => ¬e.IsDiag)).card = S.card.choose 2 := by
-- proof
  have hdiag : (S.sym2.filter (·.IsDiag)).card = S.card := by
    have heq : S.sym2.filter (·.IsDiag) = S.image Sym2.diag := by
      ext e; simp only [mem_filter, Finset.mem_sym2_iff, mem_image]
      constructor
      · intro ⟨hmem, hdiag⟩
        induction e using Sym2.ind with
        | _ a b => rw [Sym2.mk_isDiag_iff] at hdiag; subst hdiag
          exact ⟨a, hmem a (Sym2.mem_iff.mpr (Or.inl rfl)), rfl⟩
      · intro ⟨a, ha, he⟩; subst he; constructor
        · intro b hb; change b ∈ s(a, a) at hb
          rw [Sym2.mem_iff] at hb; rcases hb with rfl | rfl <;> exact ha
        · exact Sym2.diag_isDiag a
    rw [heq, card_image_of_injective _ Sym2.diag_injective]
  have h := @Finset.card_filter_add_card_filter_not _ (s := S.sym2) Sym2.IsDiag
    (Sym2.IsDiag.decidablePred _) (fun x => instDecidableNot)
  rw [hdiag, card_sym2] at h
  linarith [show (S.card + 1).choose 2 = S.card + S.card.choose 2 by
    rw [Nat.choose_succ_succ, Nat.choose_one_right]]


/--
[card_offDiag_sym2](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProbabilisticMethodsInCombinatorics/code/Chapter1/RamseyLowerBound.lean)
-/
public abbrev RamseyLowerBound.card_offDiag_sym2 := @_root_.card_offDiag_sym2_path


/--
[card_edgesWithin](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProbabilisticMethodsInCombinatorics/code/Chapter1/RamseyLowerBound.lean)
-/
@[path]
private lemma card_edgesWithin_path
  {n : ℕ}
  {S : Finset (Fin n)} :
-- imply
  (edgesWithin n S).card = S.card.choose 2 := by
-- proof
  have h_eq : (edgesWithin n S).map ⟨Subtype.val, Subtype.val_injective⟩ =
    S.sym2.filter (fun e => ¬e.IsDiag) := by
    ext e; simp only [mem_map, mem_filter, mem_univ, true_and,
      Function.Embedding.coeFn_mk, edgesWithin]
    constructor
    · rintro ⟨⟨e', he'⟩, hmem, rfl⟩; exact ⟨hmem, he'⟩
    · intro ⟨hmem, hnotdiag⟩; exact ⟨⟨e, hnotdiag⟩, hmem, rfl⟩
  rw [← card_map ⟨Subtype.val, Subtype.val_injective⟩, h_eq, card_offDiag_sym2_path]


/--
[card_edgesWithin](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProbabilisticMethodsInCombinatorics/code/Chapter1/RamseyLowerBound.lean)
-/
public abbrev RamseyLowerBound.card_edgesWithin := @_root_.card_edgesWithin_path


/--
[card_constrained](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProbabilisticMethodsInCombinatorics/code/Chapter1/RamseyLowerBound.lean)
-/
@[path]
private lemma card_constrained_path
  [Fintype α]
  [DecidableEq α]
  {s : Finset α}
  {b : Bool} :
-- imply
  Fintype.card {f : α → Bool // ∀ x ∈ s, f x = b} = 2 ^ (Fintype.card α - s.card) := by
-- proof
  rw [Fintype.card_congr (constrainedEquiv s b), Fintype.card_fun,
    Fintype.card_bool, Fintype.card_subtype_compl]; simp


/--
[card_constrained](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProbabilisticMethodsInCombinatorics/code/Chapter1/RamseyLowerBound.lean)
-/
public abbrev RamseyLowerBound.card_constrained := @_root_.card_constrained_path


/--
[card_monoSet](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProbabilisticMethodsInCombinatorics/code/Chapter1/RamseyLowerBound.lean)
-/
@[path]
private lemma card_monoSet_path
  {n : ℕ}
  {S : Finset (Fin n)}
  {b : Bool} :
-- imply
  (Finset.univ.filter (fun c : Edge n → Bool => ∀ e ∈ edgesWithin n S, c e = b)).card = 2 ^ (n.choose 2 - S.card.choose 2) := by
-- proof
  rw [← Fintype.card_subtype, card_constrained_path (edgesWithin n S) b,
    main, card_edgesWithin_path]


/--
[card_monoSet](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProbabilisticMethodsInCombinatorics/code/Chapter1/RamseyLowerBound.lean)
-/
public abbrev RamseyLowerBound.card_monoSet := @_root_.card_monoSet_path


/--
[hyp_to_nat](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProbabilisticMethodsInCombinatorics/code/Chapter1/RamseyLowerBound.lean)
-/
@[path]
private lemma hyp_to_nat_path
  {n k : ℕ}
-- given
  (h : (n.choose k : ℝ) * (2 : ℝ) ^ ((1 : ℝ) - (k.choose 2 : ℝ)) < 1) :
-- imply
  n.choose k * 2 < 2 ^ k.choose 2 := by
-- proof
  rw [Real.rpow_sub_natCast (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_one] at h
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k.choose 2 := by positivity
  have h2 : (↑(n.choose k) : ℝ) * 2 < (2 : ℝ) ^ k.choose 2 := by
    have := h; rw [mul_div_assoc'] at this; rwa [div_lt_one h2pos] at this
  exact_mod_cast h2


/--
[hyp_to_nat](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProbabilisticMethodsInCombinatorics/code/Chapter1/RamseyLowerBound.lean)
-/
public abbrev RamseyLowerBound.hyp_to_nat := @_root_.hyp_to_nat_path


/--
[bound_step](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProbabilisticMethodsInCombinatorics/code/Chapter1/RamseyLowerBound.lean)
-/
@[path]
private lemma bound_step_path
  {n k : ℕ}
-- given
  (hkn : k ≤ n)
  (h : n.choose k * 2 < 2 ^ k.choose 2) :
-- imply
  n.choose k * 2 * 2 ^ (n.choose 2 - k.choose 2) < 2 ^ n.choose 2 := by
-- proof
  have hck : k.choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 hkn
  have hpow_pos : 0 < 2 ^ (n.choose 2 - k.choose 2) :=
    Nat.pos_of_ne_zero (by positivity)
  calc n.choose k * 2 * 2 ^ (n.choose 2 - k.choose 2)
    < 2 ^ k.choose 2 * 2 ^ (n.choose 2 - k.choose 2) :=
      Nat.mul_lt_mul_of_pos_right h hpow_pos
    _ = 2 ^ n.choose 2 := by rw [← pow_add, Nat.add_sub_cancel' hck]


/--
[bound_step](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProbabilisticMethodsInCombinatorics/code/Chapter1/RamseyLowerBound.lean)
-/
public abbrev RamseyLowerBound.bound_step := @_root_.bound_step_path


/--
[clique_implies_all_true](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProbabilisticMethodsInCombinatorics/code/Chapter1/RamseyLowerBound.lean)
-/
@[path]
private lemma clique_implies_all_true_path
  {n : ℕ}
  {c : Edge n → Bool}
  {S : Finset (Fin n)}
-- given
  (hclique : (coloringToGraph c).IsClique (S : Set (Fin n))) :
-- imply
  ∀ e ∈ edgesWithin n S, c e = true := by
-- proof
  intro ⟨e, hne⟩ he
  simp only [edgesWithin, mem_filter, mem_univ, true_and] at he
  induction e using Sym2.ind with
  | _ a b =>
    rw [Sym2.mk_isDiag_iff] at hne
    have ha : a ∈ S := by
      rw [Finset.mem_sym2_iff] at he
      exact he a (Sym2.mem_iff.mpr (Or.inl rfl))
    have hb : b ∈ S := by
      rw [Finset.mem_sym2_iff] at he
      exact he b (Sym2.mem_iff.mpr (Or.inr rfl))
    have hadj := hclique ha hb hne
    unfold coloringToGraph at hadj; simp [hne] at hadj
    convert hadj using 2


/--
[clique_implies_all_true](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProbabilisticMethodsInCombinatorics/code/Chapter1/RamseyLowerBound.lean)
-/
public abbrev RamseyLowerBound.clique_implies_all_true := @_root_.clique_implies_all_true_path


/--
[compl_clique_implies_all_false](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProbabilisticMethodsInCombinatorics/code/Chapter1/RamseyLowerBound.lean)
-/
@[path]
private lemma compl_clique_implies_all_false_path
  {n : ℕ}
  {c : Edge n → Bool}
  {S : Finset (Fin n)}
-- given
  (hclique : (coloringToGraph c)ᶜ.IsClique (S : Set (Fin n))) :
-- imply
  ∀ e ∈ edgesWithin n S, c e = false := by
-- proof
  intro ⟨e, hne⟩ he
  simp only [edgesWithin, mem_filter, mem_univ, true_and] at he
  induction e using Sym2.ind with
  | _ a b =>
    rw [Sym2.mk_isDiag_iff] at hne
    have ha : a ∈ S := by
      rw [Finset.mem_sym2_iff] at he
      exact he a (Sym2.mem_iff.mpr (Or.inl rfl))
    have hb : b ∈ S := by
      rw [Finset.mem_sym2_iff] at he
      exact he b (Sym2.mem_iff.mpr (Or.inr rfl))
    have hadj := hclique ha hb hne
    simp only [SimpleGraph.compl_adj] at hadj
    unfold coloringToGraph at hadj; simp [hne] at hadj
    convert hadj using 2


/--
[compl_clique_implies_all_false](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProbabilisticMethodsInCombinatorics/code/Chapter1/RamseyLowerBound.lean)
-/
public abbrev RamseyLowerBound.compl_clique_implies_all_false := @_root_.compl_clique_implies_all_false_path


/--
[erdos_1947_ramsey_lower_bound](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProbabilisticMethodsInCombinatorics/code/Chapter1/RamseyLowerBound.lean)
-/
@[path]
private lemma erdos_1947_ramsey_lower_bound_path
  {n k : ℕ}
-- given
  (h : (n.choose k : ℝ) * (2 : ℝ) ^ ((1 : ℝ) - (k.choose 2 : ℝ)) < 1) :
-- imply
  ∃ G : SimpleGraph (Fin n), G.CliqueFree k ∧ Gᶜ.CliqueFree k := by
-- proof
  by_cases hkn : k ≤ n
  ·
    have hnat := hyp_to_nat_path h
    have hbound := bound_step_path hkn hnat
    let I := (Finset.univ : Finset (Fin n)).powersetCard k ×ˢ
      (Finset.univ : Finset Bool)
    let monoFor : Finset (Fin n) × Bool → Finset (Edge n → Bool) :=
      fun ⟨S, b⟩ => Finset.univ.filter
        (fun c => ∀ e ∈ edgesWithin n S, c e = b)
    let badSet := I.biUnion monoFor
    have hbad_lt : badSet.card < Fintype.card (Edge n → Bool) := by
      calc badSet.card
        ≤ ∑ p ∈ I, (monoFor p).card := Finset.card_biUnion_le
        _ = I.card * 2 ^ (n.choose 2 - k.choose 2) := by
          apply Finset.sum_eq_card_nsmul
          intro ⟨S, b⟩ hmem
          simp only [I, mem_product, mem_powersetCard, mem_univ,
            and_true] at hmem
          show (Finset.univ.filter (fun c : Edge n → Bool =>
            ∀ e ∈ edgesWithin n S, c e = b)).card = _
          rw [card_monoSet_path, hmem.2]
        _ = n.choose k * 2 * 2 ^ (n.choose 2 - k.choose 2) := by
          simp [I, card_product, card_powersetCard, card_univ,
            Fintype.card_fin]
        _ < 2 ^ n.choose 2 := hbound
        _ = Fintype.card (Edge n → Bool) := by
          rw [Fintype.card_fun, Fintype.card_bool, main]
    have ⟨c, hc⟩ : ∃ c : Edge n → Bool, c ∉ badSet := by
      by_contra hall; push Not at hall
      have : badSet = Finset.univ := by ext x; simp [hall x]
      rw [this, card_univ] at hbad_lt
      exact Nat.lt_irrefl _ hbad_lt
    refine ⟨coloringToGraph c, ?_, ?_⟩
    ·
      intro S hS
      have htrue := clique_implies_all_true_path hS.isClique
      have hmem_bad : c ∈ badSet := mem_biUnion.mpr
        ⟨(S, true),
          mem_product.mpr ⟨mem_powersetCard.mpr
            ⟨Finset.subset_univ _, hS.card_eq⟩, mem_univ _⟩,
          mem_filter.mpr ⟨mem_univ _, htrue⟩⟩
      exact absurd hmem_bad hc
    ·
      intro S hS
      have hfalse := compl_clique_implies_all_false_path hS.isClique
      have hmem_bad : c ∈ badSet := mem_biUnion.mpr
        ⟨(S, false),
          mem_product.mpr ⟨mem_powersetCard.mpr
            ⟨Finset.subset_univ _, hS.card_eq⟩, mem_univ _⟩,
          mem_filter.mpr ⟨mem_univ _, hfalse⟩⟩
      exact absurd hmem_bad hc
  ·
    push Not at hkn
    refine ⟨⊥, ?_, ?_⟩ <;> {
      intro s hs
      have h1 : s.card ≤ n := by
        simpa [Fintype.card_fin] using s.card_le_univ
      have h2 := hs.card_eq
      omega
    }


-- created on 2026-10-23
-- updated on 2026-12-30