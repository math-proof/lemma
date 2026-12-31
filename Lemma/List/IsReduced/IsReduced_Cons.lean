module
public import Initialize.Tactic.Attr.Basic
public import Theorem.List.Any_And_Eq_WordProd.of.Eq_WordProd.IsReduced.BruhatLE.ReducedSublistProperty.StrongExchangeCondition
public import Theorem.v1.Atlas.Buildings.code.CoxeterGroup.CoxeterHomomorphism.Part2
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open CoxeterBruhat CoxeterGroup


/--
[isReduced_tail](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/SupportWellDefined.lean)
-/
@[path]
private lemma isReduced_tail_path
  [DecidableEq B]
  [Fintype B]
  [Group W]
  {M : CoxeterMatrix B}
  {c : CoxeterSystem M W}
  {a : B}
  {l : List B}
-- given
  (h_red : c.IsReduced (a :: l)) :
-- imply
  c.IsReduced l := by
-- proof
  unfold CoxeterSystem.IsReduced at *
  have hle := c.length_wordProd_le l
  rw [c.wordProd_cons, List.length_cons] at h_red
  obtain h | h := c.length_simple_mul (c.wordProd l) a <;> omega

/--
[isReduced_dropLast](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/SupportWellDefined.lean)
-/
@[path]
private lemma isReduced_dropLast_path
  [DecidableEq B]
  [Fintype B]
  [Group W]
  {M : CoxeterMatrix B}
  {c : CoxeterSystem M W}
  {ω : List B}
-- given
  (h_ne : ω ≠ [])
  (h_red : c.IsReduced ω) :
-- imply
  c.IsReduced ω.dropLast := by
-- proof
  unfold CoxeterSystem.IsReduced at *
  have hle := c.length_wordProd_le ω.dropLast
  rw [List.dropLast_append_getLast h_ne |>.symm, c.wordProd_append, c.wordProd_singleton,
    List.length_append, List.length_singleton] at h_red
  obtain h | h := c.length_mul_simple (c.wordProd ω.dropLast) (ω.getLast h_ne) <;> omega

/--
[isReduced_length_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/SupportWellDefined.lean)
-/
@[path]
private lemma isReduced_length_eq_path
  [DecidableEq B]
  [Fintype B]
  [Group W]
  {M : CoxeterMatrix B}
  {c : CoxeterSystem M W}
  {ω₁ ω₂ : List B}
-- given
  (h₀ : c.IsReduced ω₁)
  (h₁ : c.IsReduced ω₂)
  (h_eq : c.wordProd ω₁ = c.wordProd ω₂) :
-- imply
  ω₁.length = ω₂.length := by
-- proof
  unfold CoxeterSystem.IsReduced at *
  rw [h_eq] at h₀
  rw [← h₀, h₁]

/--
[List.toFinset_sublist_subset](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/SupportWellDefined.lean)
-/
@[path]
private lemma main
  [DecidableEq B]
  {l₁ l₂ : List B}
-- given
  (h : l₁.Sublist l₂) :
-- imply
  l₁.toFinset ⊆ l₂.toFinset :=
-- proof
  fun _ hx => List.mem_toFinset.mpr (h.mem (List.mem_toFinset.mp hx))

/--
[toFinset_cover](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/SupportWellDefined.lean)
-/
@[path]
private lemma toFinset_cover_path
  [DecidableEq B]
  {a b : B}
  {l : List B} :
-- imply
  (a :: b :: l).toFinset ⊆ (b :: l).toFinset ∪ (a :: b :: l).dropLast.toFinset := by
-- proof
  intro x hx
  simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, Finset.mem_union] at *
  obtain rfl | hx := hx
  ·
    right
    rw [List.dropLast_cons_of_ne_nil (l.cons_ne_nil b)]
    simp [List.mem_cons]
  ·
    left
    exact hx

/--
[simple_injective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/CoxeterHomomorphism.lean)
-/
private lemma simple_injective_aux
  [DecidableEq B]
  [Fintype B]
  [Group W]
  {M : CoxeterMatrix B}
  {c : CoxeterSystem M W}
  {a b : B}
-- given
  (h : c.simple a = c.simple b) :
-- imply
  a = b := by
-- proof
  have hσ : sigmaLinearEquiv M a = sigmaLinearEquiv M b := by
    rw [← coxeterRepresentation_simple M c a, ← coxeterRepresentation_simple M c b, h]
  by_contra hne
  have hL : (sigmaLinearEquiv M a (e a)) a = (-1 : ℝ) := by
    rw [sigmaLinearEquiv_apply, sigma_e_self]
    simp [e, Pi.single_eq_same]
  have hR : (sigmaLinearEquiv M b (e a)) a = (1 : ℝ) := by
    rw [sigmaLinearEquiv_apply, sigma_e_other]
    simp only [e, Pi.single_eq_same]
    rw [Pi.single_eq_of_ne hne]
    ring
  have : (sigmaLinearEquiv M a (e a)) a = (sigmaLinearEquiv M b (e a)) a := by
    rw [hσ]
  linarith

/--
[support_subset](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/SupportWellDefined.lean)
-/
@[path]
private lemma support_subset_path
  [DecidableEq B]
  [Fintype B]
  [Group W]
  {M : CoxeterMatrix B}
  {c : CoxeterSystem M W}
  {ω₁ ω₂ : List B}
-- given
  (h_full : StrongExchangeCondition c)
  (h_rsp : ReducedSublistProperty c)
  (h_sec : StrongExchangeForBruhat c)
  (h_red₁ : c.IsReduced ω₁)
  (h_red₂ : c.IsReduced ω₂)
  (h_eq : c.wordProd ω₁ = c.wordProd ω₂) :
-- imply
  ω₁.toFinset ⊆ ω₂.toFinset := by
-- proof
  suffices h : ∀ (n : ℕ) {ω₁ ω₂ : List B},
    c.IsReduced ω₁ → c.IsReduced ω₂ →
    c.wordProd ω₁ = c.wordProd ω₂ → ω₁.length ≤ n →
    ω₁.toFinset ⊆ ω₂.toFinset from
    h ω₁.length h_red₁ h_red₂ h_eq le_rfl
  intro n
  induction n with
  | zero =>
    intro ω₁ ω₂ _ _ _ hlen
    have : ω₁ = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    subst this; simp
  | succ n ih =>
    intro ω₁ ω₂ hred₁ hred₂ heq hlen
    match ω₁, hred₁, hlen with
    | [], _, _ => simp
    | [a], hred_a, _ =>
      have hlen₂ : ω₂.length = 1 := by
        have := isReduced_length_eq_path hred_a hred₂ heq
        simp at this
        omega
      obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hlen₂
      simp only [c.wordProd_singleton] at heq
      have hab : a = b := simple_injective_aux heq
      subst hab
      exact Finset.Subset.refl _
    | a :: b :: rest, hred_abr, hlen_abr =>
      have hred_tail : c.IsReduced (b :: rest) :=
        isReduced_tail_path hred_abr
      have hred_drop : c.IsReduced (a :: b :: rest).dropLast :=
        isReduced_dropLast_path (List.cons_ne_nil a _) hred_abr
      have htail_sub : (b :: rest).Sublist (a :: b :: rest) := List.sublist_cons_self a _
      have htail_le : BruhatLE c (c.wordProd (b :: rest)) (c.wordProd (a :: b :: rest)) :=
        subexpression_bruhatLE_backward h_sec hred_abr rfl htail_sub rfl
      rw [heq] at htail_le
      obtain ⟨σ, hσ_sub, hσ_eq⟩ :=
        bruhatLE_subexpression_forward h_full h_rsp htail_le hred₂ rfl
      obtain ⟨τ, hτ_sub_σ, hτ_red, hτ_prod⟩ := h_rsp σ
      have hτ_prod' : c.wordProd (b :: rest) = c.wordProd τ := by
        rw [hσ_eq, hτ_prod]
      have hτ_len : τ.length = (b :: rest).length :=
        isReduced_length_eq_path hτ_red hred_tail hτ_prod'.symm
      have hτ_le_n : τ.length ≤ n := by simp only [List.length_cons] at *; omega
      have hτ_sub_ω₂ : τ.toFinset ⊆ ω₂.toFinset :=
        main (hτ_sub_σ.trans hσ_sub)
      have htail_sub_τ : (b :: rest).toFinset ⊆ τ.toFinset :=
        ih hred_tail hτ_red hτ_prod' (by simp only [List.length_cons] at *; omega)
      have htail_sub_ω₂ : (b :: rest).toFinset ⊆ ω₂.toFinset :=
        htail_sub_τ.trans hτ_sub_ω₂
      have hdrop_sub : (a :: b :: rest).dropLast.Sublist (a :: b :: rest) :=
        List.dropLast_sublist _
      have hdrop_le : BruhatLE c (c.wordProd (a :: b :: rest).dropLast)
        (c.wordProd (a :: b :: rest)) :=
        subexpression_bruhatLE_backward h_sec hred_abr rfl hdrop_sub rfl
      rw [heq] at hdrop_le
      obtain ⟨σ', hσ'_sub, hσ'_eq⟩ :=
        bruhatLE_subexpression_forward h_full h_rsp hdrop_le hred₂ rfl
      obtain ⟨τ', hτ'_sub_σ', hτ'_red, hτ'_prod⟩ := h_rsp σ'
      have hτ'_prod' : c.wordProd (a :: b :: rest).dropLast = c.wordProd τ' := by
        rw [hσ'_eq, hτ'_prod]
      have hτ'_sub_ω₂ : τ'.toFinset ⊆ ω₂.toFinset :=
        main (hτ'_sub_σ'.trans hσ'_sub)
      have hdrop_sub_τ' : (a :: b :: rest).dropLast.toFinset ⊆ τ'.toFinset :=
        ih hred_drop hτ'_red hτ'_prod' (by simp only [List.length_cons, List.length_dropLast] at *; omega)
      have hdrop_sub_ω₂ : (a :: b :: rest).dropLast.toFinset ⊆ ω₂.toFinset :=
        hdrop_sub_τ'.trans hτ'_sub_ω₂
      intro x hx
      have hcover := toFinset_cover_path (a := a) (b := b) (l := rest) hx
      simp only [Finset.mem_union] at hcover
      obtain h | h := hcover
      · exact htail_sub_ω₂ h
      · exact hdrop_sub_ω₂ h

/--
[isReduced_tail](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/SupportWellDefined.lean)
-/
public abbrev CoxeterBruhat.isReduced_tail
  [DecidableEq B]
  [Fintype B]
  [Group W]
  {M : CoxeterMatrix B}
  {c : CoxeterSystem M W}
  {a : B}
  {l : List B}
-- given
  (h_red : c.IsReduced (a :: l)) :
-- imply
  c.IsReduced l :=
-- proof
  isReduced_tail_path h_red

/--
[isReduced_dropLast](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/SupportWellDefined.lean)
-/
public abbrev CoxeterBruhat.isReduced_dropLast
  [DecidableEq B]
  [Fintype B]
  [Group W]
  {M : CoxeterMatrix B}
  {c : CoxeterSystem M W}
  {ω : List B}
-- given
  (h_ne : ω ≠ [])
  (h_red : c.IsReduced ω) :
-- imply
  c.IsReduced ω.dropLast :=
-- proof
  isReduced_dropLast_path h_ne h_red

/--
[isReduced_length_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/SupportWellDefined.lean)
-/
public abbrev CoxeterBruhat.isReduced_length_eq
  [DecidableEq B]
  [Fintype B]
  [Group W]
  {M : CoxeterMatrix B}
  {c : CoxeterSystem M W}
  {ω₁ ω₂ : List B}
-- given
  (h₀ : c.IsReduced ω₁)
  (h₁ : c.IsReduced ω₂)
  (h_eq : c.wordProd ω₁ = c.wordProd ω₂) :
-- imply
  ω₁.length = ω₂.length :=
-- proof
  isReduced_length_eq_path h₀ h₁ h_eq

/--
[List.toFinset_sublist_subset](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/SupportWellDefined.lean)
-/
public abbrev CoxeterBruhat.List.toFinset_sublist_subset
  [DecidableEq B]
  [Fintype B]
  [Group W]
  {M : CoxeterMatrix B}
  {_ : CoxeterSystem M W}
  {l₁ l₂ : List B}
-- given
  (h : l₁.Sublist l₂) :
-- imply
  l₁.toFinset ⊆ l₂.toFinset :=
-- proof
  main h

/--
[toFinset_cover](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/SupportWellDefined.lean)
-/
public abbrev CoxeterBruhat.toFinset_cover
  [DecidableEq B]
  [Fintype B]
  [Group W]
  {M : CoxeterMatrix B}
  {_ : CoxeterSystem M W}
  {a b : B}
  {l : List B} :
-- imply
  (a :: b :: l).toFinset ⊆ (b :: l).toFinset ∪ (a :: b :: l).dropLast.toFinset :=
-- proof
  toFinset_cover_path

/--
[support_subset](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/SupportWellDefined.lean)
-/
public abbrev CoxeterBruhat.support_subset
  [DecidableEq B]
  [Fintype B]
  [Group W]
  {M : CoxeterMatrix B}
  {c : CoxeterSystem M W}
  {ω₁ ω₂ : List B}
-- given
  (h_full : StrongExchangeCondition c)
  (h_rsp : ReducedSublistProperty c)
  (h_sec : StrongExchangeForBruhat c)
  (h_red₁ : c.IsReduced ω₁)
  (h_red₂ : c.IsReduced ω₂)
  (h_eq : c.wordProd ω₁ = c.wordProd ω₂) :
-- imply
  ω₁.toFinset ⊆ ω₂.toFinset :=
-- proof
  support_subset_path h_full h_rsp h_sec h_red₁ h_red₂ h_eq


-- created on 2026-10-23
-- updated on 2026-12-23
