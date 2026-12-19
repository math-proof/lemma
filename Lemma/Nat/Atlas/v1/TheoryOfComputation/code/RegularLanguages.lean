module
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.TheoryOfComputation.code.RegularLanguages
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open Computability RegularLanguages Language Set


/--
[regular_union](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/RegularLanguages.lean)
-/
@[path]
private lemma main
  {A B : Language α}
-- given
  (h_A : RegularLanguages.IsRegular A)
  (h_B : RegularLanguages.IsRegular B) :
-- imply
  RegularLanguages.IsRegular (A + B) := by
-- proof
  unfold RegularLanguages.IsRegular at *
  obtain ⟨σ₁, _, M₁, hM₁⟩ := h_A
  obtain ⟨σ₂, _, M₂, hM₂⟩ := h_B
  exact ⟨σ₁ × σ₂, inferInstance, M₁.union M₂, by simp [hM₁, hM₂]⟩

/--
[kstar_append](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/RegularLanguages.lean)
-/
@[path]
private lemma kstar_append_path
  {A : Language α}
  {x y : List α}
-- given
  (h_x : x ∈ KStar.kstar A)
  (h_y : y ∈ KStar.kstar A) :
-- imply
  x ++ y ∈ KStar.kstar A := by
-- proof
  rw [mem_kstar] at h_x h_y ⊢
  obtain ⟨L₁, hf₁, hL₁⟩ := h_x
  obtain ⟨L₂, hf₂, hL₂⟩ := h_y
  refine ⟨L₁ ++ L₂, by simp [hf₁, hf₂], ?_⟩
  intro w hw
  simp at hw
  obtain h₁ | h₂ := hw
  · exact hL₁ w h₁
  · exact hL₂ w h₂

/--
[kstar_cons](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/RegularLanguages.lean)
-/
@[path]
private lemma kstar_cons_path
  {A : Language α}
  {w y : List α}
-- given
  (h_w : w ∈ A)
  (h_y : y ∈ KStar.kstar A) :
-- imply
  w ++ y ∈ KStar.kstar A := by
-- proof
  rw [mem_kstar] at h_y ⊢
  obtain ⟨L, hf, hL⟩ := h_y
  refine ⟨w :: L, by simp [hf], ?_⟩
  intro v hv
  obtain rfl | hv := List.mem_cons.mp hv
  · exact h_w
  · exact hL v hv

/--
[kstar_split](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/RegularLanguages.lean)
-/
@[path]
private lemma kstar_split_path
  {A : Language α}
  {x y : List α}
-- given
  (h : x ++ y ∈ KStar.kstar A) :
-- imply
  (x ∈ KStar.kstar A ∧ y ∈ KStar.kstar A) ∨ (∃ p c d r, p ∈ KStar.kstar A ∧ x = p ++ c ∧ c ≠ [] ∧ c ++ d ∈ A ∧ r ∈ KStar.kstar A ∧ y = d ++ r) := by
-- proof
  rw [mem_kstar] at h
  obtain ⟨L, hfl, hL⟩ := h
  induction L generalizing x with
  | nil =>
    simp [List.flatten] at hfl
    have hx : x = [] := by cases x <;> simp_all
    subst hx
    simp at hfl
    subst hfl
    exact Or.inl ⟨nil_mem_kstar A, nil_mem_kstar A⟩
  | cons w L ih =>
    simp [List.flatten] at hfl
    have hw : w ∈ A := hL w (List.mem_cons.mpr (Or.inl rfl))
    have hL' : ∀ v ∈ L, v ∈ A := fun v hv => hL v (List.mem_cons.mpr (Or.inr hv))
    obtain ⟨c, hc1, hc2⟩ | ⟨c, hc1, hc2⟩ := List.append_eq_append_iff.mp hfl
    ·
      if hx : x = [] then
        subst hx
        simp at hc1
        subst hc1
        left
        exact ⟨nil_mem_kstar A, hc2 ▸ kstar_cons_path hw (join_mem_kstar hL')⟩
      else
        right
        exact ⟨[], x, c, L.flatten, nil_mem_kstar A, by simp, hx,
          hc1 ▸ hw, join_mem_kstar hL', hc2⟩
    ·
      obtain ⟨hc_star, hy_star⟩ | ⟨p, c', d, r, hp, hcp, hc', hcd, hr, hyr⟩ := ih hc2.symm hL'
      ·
        left
        exact ⟨hc1 ▸ kstar_cons_path hw hc_star, hy_star⟩
      ·
        right
        exact ⟨w ++ p, c', d, r, kstar_cons_path hw hp,
          by rw [hc1, hcp, List.append_assoc], hc', hcd, hr, hyr⟩

/--
[kstar_leftQuotient_transfer](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/RegularLanguages.lean)
-/
@[path]
private lemma kstar_leftQuotient_transfer_path
  {A : Language α}
  {x₁ x₂ y : List α}
-- given
  (h_S : A.leftQuotient '' { c | ∃ p ∈ KStar.kstar A, x₁ = p ++ c ∧ c ≠ [] } ⊆ A.leftQuotient '' { c | ∃ p ∈ KStar.kstar A, x₂ = p ++ c ∧ c ≠ [] })
  (h_B : x₁ ∈ KStar.kstar A → x₂ ∈ KStar.kstar A)
  (h_y : x₁ ++ y ∈ KStar.kstar A) :
-- imply
  x₂ ++ y ∈ KStar.kstar A := by
-- proof
  obtain ⟨hx₁_star, hy_star⟩ | ⟨p, c, d, r, hp, hxpc, hc, hcd, hr, hyr⟩ := kstar_split_path h_y
  ·
    exact kstar_append_path (h_B hx₁_star) hy_star
  ·
    have hmem : A.leftQuotient c ∈
      A.leftQuotient '' { c | ∃ p ∈ KStar.kstar A, x₁ = p ++ c ∧ c ≠ [] } :=
      ⟨c, ⟨p, hp, hxpc, hc⟩, rfl⟩
    obtain ⟨c', ⟨p', hp', hx₂pc', _⟩, heq⟩ := h_S hmem
    have hd : d ∈ A.leftQuotient c' := by rwa [heq, mem_leftQuotient]
    subst hyr
    rw [hx₂pc', List.append_assoc,
        show c' ++ (d ++ r) = c' ++ d ++ r from (List.append_assoc _ _ _).symm]
    exact kstar_append_path hp' (kstar_cons_path ((mem_leftQuotient c' d).mp hd) hr)

/--
[leftQuotient_kstar_determined](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/RegularLanguages.lean)
-/
@[path]
private lemma leftQuotient_kstar_determined_path
  {A : Language α}
  {x₁ x₂ : List α}
-- given
  (h_S : A.leftQuotient '' { c | ∃ p ∈ KStar.kstar A, x₁ = p ++ c ∧ c ≠ [] } = A.leftQuotient '' { c | ∃ p ∈ KStar.kstar A, x₂ = p ++ c ∧ c ≠ [] })
  (h_B : (x₁ ∈ KStar.kstar A) = (x₂ ∈ KStar.kstar A)) :
-- imply
  (KStar.kstar A).leftQuotient x₁ = (KStar.kstar A).leftQuotient x₂ := by
-- proof
  ext y
  simp only [mem_leftQuotient]
  exact ⟨kstar_leftQuotient_transfer_path (h_S ▸ le_refl _) (h_B ▸ id),
         kstar_leftQuotient_transfer_path (h_S.symm ▸ le_refl _) (h_B.symm ▸ id)⟩

/--
[finite_range_prop](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/RegularLanguages.lean)
-/
@[path]
private lemma finite_range_prop_path
-- given
  (f : X → Prop) :
-- imply
  Set.Finite (Set.range f) := by
-- proof
  apply Set.Finite.subset (Set.Finite.insert True (Set.finite_singleton False))
  intro p ⟨n, hn⟩
  subst hn
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  if h : f n then
    left
    exact propext ⟨fun _ => trivial, fun _ => h⟩
  else
    right
    exact propext ⟨fun hf => absurd hf h, False.elim⟩

/--
[regular_star](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/RegularLanguages.lean)
-/
@[path]
private lemma regular_star_path
  {A : Language α}
-- given
  (h_A : A.IsRegular) :
-- imply
  (KStar.kstar A).IsRegular := by
-- proof
  apply Language.IsRegular.of_finite_range_leftQuotient
  set descr : List α → Set (Language α) × Prop :=
    fun x => (A.leftQuotient '' { c | ∃ p ∈ KStar.kstar A, x = p ++ c ∧ c ≠ [] },
              x ∈ KStar.kstar A) with descr_def
  have hfin_descr : (Set.range descr).Finite := by
    apply Set.Finite.subset
      (Set.Finite.prod h_A.finite_range_leftQuotient.powerset (finite_range_prop_path _))
    rintro ⟨S, b⟩ ⟨x, hx⟩
    simp only [descr_def] at hx
    refine ⟨?_, ⟨x, (Prod.ext_iff.mp hx).2⟩⟩
    rw [Set.mem_powerset_iff, ← (Prod.ext_iff.mp hx).1]
    simp
  have hfactor : ∀ x₁ x₂, descr x₁ = descr x₂ →
      (KStar.kstar A).leftQuotient x₁ = (KStar.kstar A).leftQuotient x₂ := by
    intro x₁ x₂ h
    exact leftQuotient_kstar_determined_path (A := A) (x₁ := x₁) (x₂ := x₂)
      (Prod.ext_iff.mp h).1 (Prod.ext_iff.mp h).2
  apply Set.Finite.subset
    (hfin_descr.image ((KStar.kstar A).leftQuotient ∘ Function.invFun descr))
  rintro L ⟨x, rfl⟩
  exact ⟨descr x, ⟨x, rfl⟩, hfactor _ _ (Function.invFun_eq ⟨x, rfl⟩)⟩

/--
[DFA.pumping_lemma'](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/RegularLanguages.lean)
-/
@[path]
private lemma dfa_pumping_lemma'_path
  [Fintype σ]
  {M : DFA α σ}
  {s : List α}
-- given
  (h_s : s ∈ M.accepts)
  (h_len : Fintype.card σ ≤ s.length) :
-- imply
  ∃ x y z, s = x ++ y ++ z ∧ x.length + y.length ≤ Fintype.card σ ∧ y ≠ [] ∧ {x} * {y}∗ * {z} ≤ M.accepts :=
-- proof
  M.pumping_lemma h_s h_len

/--
[pumping_lemma](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/RegularLanguages.lean)
-/
@[path]
private lemma pumping_lemma_path
  {A : Language α}
-- given
  (h_A : RegularLanguages.IsRegular A) :
-- imply
  ∃ p : ℕ, p > 0 ∧ ∀ s ∈ A, p ≤ s.length → ∃ x y z : List α, s = x ++ y ++ z ∧ x.length + y.length ≤ p ∧ y ≠ [] ∧ {x} * {y}∗ * {z} ≤ A := by
-- proof
  obtain ⟨σ, hfin, M, hM⟩ := h_A
  have : Nonempty σ := ⟨M.start⟩
  refine ⟨Fintype.card σ, Fintype.card_pos, ?_⟩
  intro s hs hlen
  rw [← hM] at hs
  obtain ⟨x, y, z, hsplit, hxylen, hne, hpump⟩ := M.pumping_lemma hs hlen
  exact ⟨x, y, z, hsplit, hxylen, hne, hM ▸ hpump⟩

/--
[leftQuotient_mul_determined](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/RegularLanguages.lean)
-/
@[path]
private lemma leftQuotient_mul_determined_path
  {A B : Language α}
  {x₁ x₂ : List α}
-- given
  (h_left : A.leftQuotient x₁ = A.leftQuotient x₂)
  (h_right : B.leftQuotient '' { c | ∃ a ∈ A, x₁ = a ++ c } = B.leftQuotient '' { c | ∃ a ∈ A, x₂ = a ++ c }) :
-- imply
  (A * B).leftQuotient x₁ = (A * B).leftQuotient x₂ := by
-- proof
  ext y
  simp only [mem_leftQuotient, Language.mem_mul]
  constructor
  ·
    rintro ⟨a, ha, b, hb, hab⟩
    obtain ⟨c, hc1, hc2⟩ | ⟨c, hc1, hc2⟩ := List.append_eq_append_iff.mp hab
    ·
      have hmem : B.leftQuotient c ∈ B.leftQuotient '' { c | ∃ a ∈ A, x₁ = a ++ c } :=
        ⟨c, ⟨a, ha, hc1⟩, rfl⟩
      rw [h_right] at hmem
      obtain ⟨c', ⟨a', ha', hc1'⟩, heq⟩ := hmem
      refine ⟨a', ha', c' ++ y, ?_, by rw [hc1', List.append_assoc]⟩
      rw [← mem_leftQuotient, heq, mem_leftQuotient]
      simpa using hc2 ▸ hb
    ·
      exact ⟨x₂ ++ c,
        by rwa [← mem_leftQuotient, ← h_left, mem_leftQuotient, ← hc1],
        b, hb, by rw [List.append_assoc, hc2.symm]⟩
  ·
    rintro ⟨a, ha, b, hb, hab⟩
    obtain ⟨c, hc1, hc2⟩ | ⟨c, hc1, hc2⟩ := List.append_eq_append_iff.mp hab
    ·
      have hmem : B.leftQuotient c ∈ B.leftQuotient '' { c | ∃ a ∈ A, x₂ = a ++ c } :=
        ⟨c, ⟨a, ha, hc1⟩, rfl⟩
      rw [← h_right] at hmem
      obtain ⟨c', ⟨a', ha', hc1'⟩, heq⟩ := hmem
      refine ⟨a', ha', c' ++ y, ?_, by rw [hc1', List.append_assoc]⟩
      rw [← mem_leftQuotient, heq, mem_leftQuotient]
      simpa using hc2 ▸ hb
    ·
      exact ⟨x₁ ++ c,
        by rwa [← mem_leftQuotient, h_left, mem_leftQuotient, ← hc1],
        b, hb, by rw [List.append_assoc, hc2.symm]⟩

/--
[regular_concat](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/RegularLanguages.lean)
-/
@[path]
private lemma regular_concat_path
  {A B : Language α}
-- given
  (h_A : A.IsRegular)
  (h_B : B.IsRegular) :
-- imply
  (A * B).IsRegular := by
-- proof
  apply Language.IsRegular.of_finite_range_leftQuotient
  set descr : List α → Language α × Set (Language α) :=
    fun x => (A.leftQuotient x, B.leftQuotient '' { c | ∃ a ∈ A, x = a ++ c }) with descr_def
  have hfin_descr : (range descr).Finite := by
    apply Set.Finite.subset
      (Set.Finite.prod h_A.finite_range_leftQuotient h_B.finite_range_leftQuotient.powerset)
    rintro ⟨L, S⟩ ⟨x, hx⟩
    simp only [descr_def] at hx
    refine ⟨⟨x, (Prod.ext_iff.mp hx).1⟩, ?_⟩
    rw [mem_powerset_iff, ← (Prod.ext_iff.mp hx).2]
    simp
  have hfactor : ∀ x₁ x₂, descr x₁ = descr x₂ →
      (A * B).leftQuotient x₁ = (A * B).leftQuotient x₂ := by
    intro x₁ x₂ h
    exact leftQuotient_mul_determined_path (A := A) (B := B) (x₁ := x₁) (x₂ := x₂)
      (Prod.ext_iff.mp h).1 (Prod.ext_iff.mp h).2
  apply Set.Finite.subset (hfin_descr.image ((A * B).leftQuotient ∘ Function.invFun descr))
  rintro L ⟨x, rfl⟩
  exact ⟨descr x, ⟨x, rfl⟩, hfactor _ _ (Function.invFun_eq ⟨x, rfl⟩)⟩

/--
[regular_union](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/RegularLanguages.lean)
-/
public abbrev RegularLanguages.regular_union
  {A B : Language α}
-- given
  (hA : RegularLanguages.IsRegular A)
  (hB : RegularLanguages.IsRegular B) :
-- imply
  RegularLanguages.IsRegular (A + B) :=
-- proof
  main hA hB

/--
[kstar_append](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/RegularLanguages.lean)
-/
public abbrev RegularLanguages.kstar_append
  {A : Language α}
  {x y : List α}
-- given
  (hx : x ∈ KStar.kstar A)
  (hy : y ∈ KStar.kstar A) :
-- imply
  x ++ y ∈ KStar.kstar A :=
-- proof
  kstar_append_path hx hy

/--
[kstar_cons](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/RegularLanguages.lean)
-/
public abbrev RegularLanguages.kstar_cons
  {A : Language α}
  {w y : List α}
-- given
  (hw : w ∈ A)
  (hy : y ∈ KStar.kstar A) :
-- imply
  w ++ y ∈ KStar.kstar A :=
-- proof
  kstar_cons_path hw hy

/--
[kstar_split](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/RegularLanguages.lean)
-/
public abbrev RegularLanguages.kstar_split
  {A : Language α}
  {x y : List α}
-- given
  (h : x ++ y ∈ KStar.kstar A) :
-- imply
  (x ∈ KStar.kstar A ∧ y ∈ KStar.kstar A) ∨ (∃ p c d r, p ∈ KStar.kstar A ∧ x = p ++ c ∧ c ≠ [] ∧ c ++ d ∈ A ∧ r ∈ KStar.kstar A ∧ y = d ++ r) :=
-- proof
  kstar_split_path h

/--
[kstar_leftQuotient_transfer](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/RegularLanguages.lean)
-/
public abbrev RegularLanguages.kstar_leftQuotient_transfer
  {A : Language α}
  {x₁ x₂ y : List α}
-- given
  (hS : A.leftQuotient '' { c | ∃ p ∈ KStar.kstar A, x₁ = p ++ c ∧ c ≠ [] } ⊆ A.leftQuotient '' { c | ∃ p ∈ KStar.kstar A, x₂ = p ++ c ∧ c ≠ [] })
  (hB : x₁ ∈ KStar.kstar A → x₂ ∈ KStar.kstar A)
  (hy : x₁ ++ y ∈ KStar.kstar A) :
-- imply
  x₂ ++ y ∈ KStar.kstar A :=
-- proof
  kstar_leftQuotient_transfer_path hS hB hy

/--
[leftQuotient_kstar_determined](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/RegularLanguages.lean)
-/
public abbrev RegularLanguages.leftQuotient_kstar_determined
  (A : Language α)
  (x₁ x₂ : List α)
-- given
  (hS : A.leftQuotient '' { c | ∃ p ∈ KStar.kstar A, x₁ = p ++ c ∧ c ≠ [] } = A.leftQuotient '' { c | ∃ p ∈ KStar.kstar A, x₂ = p ++ c ∧ c ≠ [] })
  (hB : (x₁ ∈ KStar.kstar A) = (x₂ ∈ KStar.kstar A)) :
-- imply
  (KStar.kstar A).leftQuotient x₁ = (KStar.kstar A).leftQuotient x₂ :=
-- proof
  leftQuotient_kstar_determined_path (A := A) (x₁ := x₁) (x₂ := x₂) hS hB

/--
[finite_range_prop](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/RegularLanguages.lean)
-/
public abbrev RegularLanguages.finite_range_prop
-- given
  (f : X → Prop) :
-- imply
  Set.Finite (Set.range f) :=
-- proof
  finite_range_prop_path f

/--
[regular_star](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/RegularLanguages.lean)
-/
public abbrev RegularLanguages.regular_star
  {A : Language α}
-- given
  (hA : A.IsRegular) :
-- imply
  (KStar.kstar A).IsRegular :=
-- proof
  regular_star_path hA

/--
[DFA.pumping_lemma'](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/RegularLanguages.lean)
-/
public abbrev RegularLanguages.DFA.pumping_lemma'
  {M : DFA α σ}
  [Fintype σ]
  {s : List α}
-- given
  (hs : s ∈ M.accepts)
  (hlen : Fintype.card σ ≤ s.length) :
-- imply
  ∃ x y z, s = x ++ y ++ z ∧ x.length + y.length ≤ Fintype.card σ ∧ y ≠ [] ∧ {x} * {y}∗ * {z} ≤ M.accepts :=
-- proof
  dfa_pumping_lemma'_path hs hlen

/--
[pumping_lemma](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/RegularLanguages.lean)
-/
public abbrev RegularLanguages.pumping_lemma
  {A : Language α}
-- given
  (hA : RegularLanguages.IsRegular A) :
-- imply
  ∃ p : ℕ, 0 < p ∧ ∀ s ∈ A, p ≤ s.length → ∃ x y z : List α, s = x ++ y ++ z ∧ x.length + y.length ≤ p ∧ y ≠ [] ∧ {x} * {y}∗ * {z} ≤ A :=
-- proof
  pumping_lemma_path hA

/--
[leftQuotient_mul_determined](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/RegularLanguages.lean)
-/
public abbrev RegularLanguages.leftQuotient_mul_determined
  (A B : Language α)
  (x₁ x₂ : List α)
-- given
  (h1 : A.leftQuotient x₁ = A.leftQuotient x₂)
  (h2 : B.leftQuotient '' { c | ∃ a ∈ A, x₁ = a ++ c } = B.leftQuotient '' { c | ∃ a ∈ A, x₂ = a ++ c }) :
-- imply
  (A * B).leftQuotient x₁ = (A * B).leftQuotient x₂ :=
-- proof
  leftQuotient_mul_determined_path (A := A) (B := B) (x₁ := x₁) (x₂ := x₂) h1 h2

/--
[regular_concat](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfComputation/code/RegularLanguages.lean)
-/
public abbrev RegularLanguages.regular_concat
  {A B : Language α}
-- given
  (hA : A.IsRegular)
  (hB : B.IsRegular) :
-- imply
  (A * B).IsRegular :=
-- proof
  regular_concat_path hA hB


-- created on 2026-10-23
-- updated on 2026-12-19
