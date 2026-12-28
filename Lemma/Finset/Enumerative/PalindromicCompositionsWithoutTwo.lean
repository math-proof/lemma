import Mathlib
import Initialize.Tactic.Attr.Basic
import Mathlib.Data.List.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Combinatorics.Enumerative.Composition
import Mathlib.Data.Int.Star
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Theorem.Combinatorics.Enumerative.PalindromicCompositionsWithoutTwo.Part2
import Def.Nat.SetListNat
import Notation.Algebra.Power
open MetaMathlibExt


/--
[phi_ne_nil](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/PalindromicCompositionsWithoutTwo.lean)
-/
@[path]
private lemma phi_ne_nil
-- given
  (c : List ℕ) :
-- imply
  phi c ≠ [] := by
-- proof
  induction c using List.bidirectionalRecOn with
  | H0 => simp | H1 a => simp | Hn a l b _ => simp

/--
[psi_reverse](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/PalindromicCompositionsWithoutTwo.lean)
-/
@[path]
private lemma psi_reverse
  :
-- imply
  ∀ d : List ℕ, (psi d).reverse = psi d := by
-- proof
  intro d
  induction d using psi.induct with
  | case1 => simp [psi]
  | case2 => simp [psi]
  | case3 a h => simp [psi, h]
  | case4 a x rest ih =>
    rw [psi]
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append]
    rw [ih]

/--
[psi_sum](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/PalindromicCompositionsWithoutTwo.lean)
-/
@[path]
private lemma psi_sum
  :
-- imply
  ∀ d : List ℕ, (∀ a ∈ d, a ≥ 1) → d ≠ [] → (psi d).sum = 2 * d.sum - 2 := by
-- proof
  intro d
  induction d using psi.induct with
  | case1 => simp
  | case2 => simp [psi]
  | case3 a h =>
    intro hpos _
    have : a ≥ 1 := hpos a (by simp)
    simp only [psi, h, ite_false, List.sum_cons, List.sum_nil]
    omega
  | case4 a x rest ih =>
    intro hpos _
    have hposrest : ∀ b ∈ (a :: rest), b ≥ 1 := by
      intro b hb
      obtain rfl | hb := List.mem_cons.mp hb
      ·
        exact hpos b (by simp)
      ·
        exact hpos b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))
    have IH := ih hposrest (by simp)
    have hx : x ≥ 1 := hpos x (by simp)
    have ha : a ≥ 1 := hpos a (by simp)
    have e1 : (psi (a :: x :: rest)).sum = 2 * x + (psi (a :: rest)).sum := by
      rw [psi]; simp [List.sum_append]; ring
    rw [e1, IH]
    simp only [List.sum_cons]
    omega

/--
[psi_valid](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/PalindromicCompositionsWithoutTwo.lean)
-/
@[path]
private lemma psi_valid
  :
-- imply
  ∀ d : List ℕ, (∀ a ∈ d, a > 0 ∧ a ≠ 2) → d ≠ [] → ∀ b ∈ psi d, b > 0 ∧ b ≠ 2 := by
-- proof
  intro d
  induction d using psi.induct with
  | case1 => simp
  | case2 => simp [psi]
  | case3 a h =>
    intro hval _
    have := hval a (by simp)
    simp only [psi, h, ite_false, List.mem_singleton]
    rintro b rfl
    omega
  | case4 a x rest ih =>
    intro hval _
    have hval' : ∀ c ∈ (a :: rest), c > 0 ∧ c ≠ 2 := by
      intro c hc
      obtain rfl | hc := List.mem_cons.mp hc
      ·
        exact hval c (by simp)
      ·
        exact hval c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc))
    have IH := ih hval' (by simp)
    have hx := hval x (by simp)
    rw [psi]
    intro b hb
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
    obtain (rfl | hb) | rfl := hb
    ·
      exact hx
    ·
      exact IH b hb
    ·
      exact hx

/--
[phi_psi](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/PalindromicCompositionsWithoutTwo.lean)
-/
@[path]
private lemma phi_psi
  :
-- imply
  ∀ d : List ℕ, (∀ a ∈ d, a > 0 ∧ a ≠ 2) → d ≠ [] → phi (psi d) = d := by
-- proof
  intro d
  induction d using psi.induct with
  | case1 => intro _ hne; exact absurd rfl hne
  | case2 => intro _ _; simp [psi]
  | case3 a h =>
    intro hval _
    have ha := (hval a (by simp)).1
    simp only [psi, h, ite_false, phi_singleton]
    congr 1
    omega
  | case4 a x rest ih =>
    intro hval _
    have hval' : ∀ c ∈ (a :: rest), c > 0 ∧ c ≠ 2 := by
      intro c hc
      obtain rfl | hc := List.mem_cons.mp hc
      ·
        exact hval c (by simp)
      ·
        exact hval c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc))
    have IH := ih hval' (by simp)
    have hpsi : psi (a :: x :: rest) = x :: (psi (a :: rest) ++ [x]) := by
      rw [psi, List.cons_append]
    rw [hpsi, phi_cons_append, IH]
    simp

/--
[psi_phi](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/PalindromicCompositionsWithoutTwo.lean)
-/
@[path]
private lemma psi_phi
  :
-- imply
  ∀ c : List ℕ, c.reverse = c → (∀ a ∈ c, a > 0 ∧ a ≠ 2) → Even c.sum → psi (phi c) = c := by
-- proof
  intro c
  induction c using List.bidirectionalRecOn with
  | H0 => intro _ _ _; simp [psi]
  | H1 m =>
    intro _ hval heven
    have hme : Even m := by simpa using heven
    have hm0 : m > 0 := (hval m (by simp)).1
    simp only [phi_singleton]
    have h1 : m / 2 + 1 ≠ 1 := by obtain ⟨t, ht⟩ := hme; omega
    have h3 : 2 * (m / 2 + 1 - 1) = m := by obtain ⟨t, ht⟩ := hme; omega
    rw [psi]; simp only [h1, ite_false]; rw [h3]
  | Hn a l b ih =>
    intro hpal hval heven
    have key : b :: (l.reverse ++ [a]) = a :: (l ++ [b]) := by
      conv_rhs => rw [← hpal]
      simp
    rw [List.cons.injEq] at key
    obtain ⟨hba, hll⟩ := key
    subst hba
    have hlrev : l.reverse = l := by simpa using hll
    have hval_l : ∀ x ∈ l, x > 0 ∧ x ≠ 2 := fun x hx => hval x (by simp [hx])
    have heven_l : Even l.sum := by
      have hsum_c : (b :: (l ++ [b])).sum = l.sum + 2 * b := by
        simp only [List.sum_cons, List.sum_append, List.sum_nil]; omega
      rw [Nat.even_iff] at heven ⊢
      rw [hsum_c] at heven; omega
    have IHl := ih hlrev hval_l heven_l
    obtain ⟨h, t, hpl⟩ : ∃ h t, phi l = h :: t := by
      cases hpe : phi l with
      | nil => exact absurd hpe (phi_ne_nil l)
      | cons h t => exact ⟨h, t, rfl⟩
    rw [phi_cons_append, hpl]
    simp only [List.headI_cons, List.tail_cons]
    rw [psi, ← hpl, IHl]
    simp

/--
[phi_valid](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/PalindromicCompositionsWithoutTwo.lean)
-/
@[path]
private lemma phi_valid
  :
-- imply
  ∀ c : List ℕ, c.reverse = c → (∀ a ∈ c, a > 0 ∧ a ≠ 2) → Even c.sum → ∀ x ∈ phi c, x > 0 ∧ x ≠ 2 := by
-- proof
  intro c
  induction c using List.bidirectionalRecOn with
  | H0 => intro _ _ _; simp
  | H1 m =>
    intro _ hval heven
    have hme : Even m := by simpa using heven
    have hm := hval m (by simp)
    simp only [phi_singleton, List.mem_singleton]
    rintro x rfl
    obtain ⟨t, ht⟩ := hme
    omega
  | Hn a l b ih =>
    intro hpal hval heven
    have key : b :: (l.reverse ++ [a]) = a :: (l ++ [b]) := by
      conv_rhs => rw [← hpal]
      simp
    rw [List.cons.injEq] at key
    obtain ⟨hba, hll⟩ := key
    subst hba
    have hlrev : l.reverse = l := by simpa using hll
    have hval_l : ∀ x ∈ l, x > 0 ∧ x ≠ 2 := fun x hx => hval x (by simp [hx])
    have heven_l : Even l.sum := by
      have hsum_c : (b :: (l ++ [b])).sum = l.sum + 2 * b := by
        simp only [List.sum_cons, List.sum_append, List.sum_nil]; omega
      rw [Nat.even_iff] at heven ⊢
      rw [hsum_c] at heven; omega
    have IHl := ih hlrev hval_l heven_l
    obtain ⟨h, t, hpl⟩ : ∃ h t, phi l = h :: t := by
      cases hpe : phi l with
      | nil => exact absurd hpe (phi_ne_nil l)
      | cons h t => exact ⟨h, t, rfl⟩
    rw [phi_cons_append, hpl]
    simp only [List.headI_cons, List.tail_cons, List.mem_cons]
    rintro x (rfl | rfl | hx)
    ·
      exact IHl x (by rw [hpl]; simp)
    ·
      exact hval x (by simp)
    ·
      exact IHl x (by rw [hpl]; simp [hx])

/--
[phi_sum](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/PalindromicCompositionsWithoutTwo.lean)
-/
@[path]
private lemma phi_sum
  {c : List ℕ}
  {k : ℕ}
-- given
  (h₀ : c ∈ palSet (2 * k)) :
-- imply
  (phi c).sum = k + 1 := by
-- proof
  simp only [palSet, Set.mem_ofPred_eq] at h₀
  obtain ⟨hval, hsum, hrev⟩ := h₀
  have heven : Even c.sum := ⟨k, by rw [hsum]; exact two_mul k⟩
  have hpv := phi_valid c hrev hval heven
  have h1 := psi_sum (phi c) (fun a ha => (hpv a ha).1) (phi_ne_nil c)
  rw [psi_phi c hrev hval heven] at h1
  obtain ⟨h, t, he⟩ : ∃ h t, phi c = h :: t := by
    cases hpe : phi c with
    | nil => exact absurd hpe (phi_ne_nil c)
    | cons h t => exact ⟨h, t, rfl⟩
  have hpos : 1 ≤ (phi c).sum := by
    rw [he, List.sum_cons]
    have := (hpv h (by rw [he]; simp)).1
    omega
  omega

/--
[conj1](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/PalindromicCompositionsWithoutTwo.lean)
-/
@[path]
private lemma conj1
-- given
  (k : ℕ) :
-- imply
  (palSet (2 * k)).ncard = (compSet (k + 1)).ncard := by
-- proof
  have hli : Set.LeftInvOn phi psi (compSet (k + 1)) := by
    intro d hd
    simp only [compSet, Set.mem_ofPred_eq] at hd
    apply phi_psi d hd.1
    rintro rfl
    simp at hd
  rw [← Set.InjOn.ncard_image hli.injOn]
  congr 1
  ext c
  simp only [Set.mem_image, compSet, palSet, Set.mem_ofPred_eq]
  constructor
  ·
    rintro ⟨hval, hsum, hrev⟩
    have heven : Even c.sum := ⟨k, by rw [hsum]; exact two_mul k⟩
    refine ⟨phi c, ⟨phi_valid c hrev hval heven, ?_⟩, psi_phi c hrev hval heven⟩
    exact phi_sum (by simp only [palSet, Set.mem_ofPred_eq]; exact ⟨hval, hsum, hrev⟩)
  ·
    rintro ⟨d, ⟨hval, hsum⟩, rfl⟩
    have hne : d ≠ [] := by rintro rfl; simp at hsum
    refine ⟨psi_valid d hval hne, ?_, psi_reverse d⟩
    rw [psi_sum d (fun a ha => (hval a ha).1) hne, hsum]; omega

/--
[phiO_ne_nil](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/PalindromicCompositionsWithoutTwo.lean)
-/
@[path]
private lemma phiO_ne_nil
  :
-- imply
  ∀ c : List ℕ, c ≠ [] → phiO c ≠ [] := by
-- proof
  intro c
  induction c using List.bidirectionalRecOn with
  | H0 => intro h; exact absurd rfl h
  | H1 a => intro _; simp
  | Hn a l b _ => intro _; simp

/--
[psiO_reverse](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/PalindromicCompositionsWithoutTwo.lean)
-/
@[path]
private lemma psiO_reverse
  :
-- imply
  ∀ d : List ℕ, (psiO d).reverse = psiO d := by
-- proof
  intro d
  induction d using psiO.induct with
  | case1 => simp [psiO]
  | case2 a => simp [psiO]
  | case3 a x rest ih =>
    rw [psiO]
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append]
    rw [ih]

/--
[psiO_sum](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/PalindromicCompositionsWithoutTwo.lean)
-/
@[path]
private lemma psiO_sum
  :
-- imply
  ∀ d : List ℕ, (∀ p ∈ d, p > 0) → d ≠ [] → (psiO d).sum = 2 * d.sum - 1 := by
-- proof
  intro d
  induction d using psiO.induct with
  | case1 => simp
  | case2 a =>
    intro hpos _
    have : a ≥ 1 := hpos a (by simp)
    simp only [psiO, List.sum_cons, List.sum_nil]
    omega
  | case3 a x rest ih =>
    intro hpos _
    have hpos' : ∀ p ∈ (a :: rest), p > 0 := by
      intro p hp
      obtain rfl | hp := List.mem_cons.mp hp
      ·
        exact hpos p (by simp)
      ·
        exact hpos p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))
    have IH := ih hpos' (by simp)
    have hx : x > 0 := hpos x (by simp)
    have ha : a > 0 := hpos a (by simp)
    have e1 : (psiO (a :: x :: rest)).sum = 2 * x + (psiO (a :: rest)).sum := by
      rw [psiO]; simp [List.sum_append]; ring
    rw [e1, IH]; simp only [List.sum_cons]; omega

/--
[psiO_valid](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/PalindromicCompositionsWithoutTwo.lean)
-/
@[path]
private lemma psiO_valid
  :
-- imply
  ∀ d : List ℕ, (∀ p ∈ d, p > 0) → (∀ p ∈ d.tail, p ≠ 2) → d ≠ [] → ∀ b ∈ psiO d, b > 0 ∧ b ≠ 2 := by
-- proof
  intro d
  induction d using psiO.induct with
  | case1 => simp
  | case2 a =>
    intro hpos _ _
    have : a > 0 := hpos a (by simp)
    simp only [psiO, List.mem_singleton]
    rintro b rfl
    omega
  | case3 a x rest ih =>
    intro hpos htail _
    have hpos' : ∀ p ∈ (a :: rest), p > 0 := by
      intro p hp
      obtain rfl | hp := List.mem_cons.mp hp
      ·
        exact hpos p (by simp)
      ·
        exact hpos p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))
    have htail' : ∀ p ∈ (a :: rest).tail, p ≠ 2 := by
      intro p hp
      simp only [List.tail_cons] at hp
      exact htail p (by simp only [List.tail_cons]; exact List.mem_cons_of_mem _ hp)
    have IH := ih hpos' htail' (by simp)
    have hx0 : x > 0 := hpos x (by simp)
    have hx2 : x ≠ 2 := htail x (by simp only [List.tail_cons]; simp)
    rw [psiO]
    intro b hb
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
    obtain (rfl | hb) | rfl := hb
    ·
      exact ⟨hx0, hx2⟩
    ·
      exact IH b hb
    ·
      exact ⟨hx0, hx2⟩

/--
[phiO_psiO](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/PalindromicCompositionsWithoutTwo.lean)
-/
@[path]
private lemma phiO_psiO
  :
-- imply
  ∀ d : List ℕ, (∀ p ∈ d, p > 0) → d ≠ [] → phiO (psiO d) = d := by
-- proof
  intro d
  induction d using psiO.induct with
  | case1 => intro _ hne; exact absurd rfl hne
  | case2 a =>
    intro hpos _
    have ha := hpos a (by simp)
    simp only [psiO, phiO_singleton]
    congr 1; omega
  | case3 a x rest ih =>
    intro hpos _
    have hpos' : ∀ p ∈ (a :: rest), p > 0 := by
      intro p hp
      obtain rfl | hp := List.mem_cons.mp hp
      ·
        exact hpos p (by simp)
      ·
        exact hpos p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))
    have IH := ih hpos' (by simp)
    have hpsi : psiO (a :: x :: rest) = x :: (psiO (a :: rest) ++ [x]) := by
      rw [psiO, List.cons_append]
    rw [hpsi, phiO_cons_append, IH]; simp

/--
[psiO_phiO](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/PalindromicCompositionsWithoutTwo.lean)
-/
@[path]
private lemma psiO_phiO
  :
-- imply
  ∀ c : List ℕ, c.reverse = c → (∀ a ∈ c, a > 0 ∧ a ≠ 2) → Odd c.sum → psiO (phiO c) = c := by
-- proof
  intro c
  induction c using List.bidirectionalRecOn with
  | H0 => intro _ _ hodd; simp at hodd
  | H1 m =>
    intro _ _ hodd
    have hmo : Odd m := by simpa using hodd
    simp only [phiO_singleton]
    obtain ⟨s, hs⟩ := hmo
    rw [psiO]; congr 1; omega
  | Hn a l b ih =>
    intro hpal hval hodd
    have key : b :: (l.reverse ++ [a]) = a :: (l ++ [b]) := by
      conv_rhs => rw [← hpal]; simp
    rw [List.cons.injEq] at key
    obtain ⟨hba, hll⟩ := key
    subst hba
    have hlrev : l.reverse = l := by simpa using hll
    have hval_l : ∀ x ∈ l, x > 0 ∧ x ≠ 2 := fun x hx => hval x (by simp [hx])
    have hodd_l : Odd l.sum := by
      have hsum_c : (b :: (l ++ [b])).sum = l.sum + 2 * b := by
        simp only [List.sum_cons, List.sum_append, List.sum_nil]; omega
      rw [Nat.odd_iff] at hodd ⊢
      rw [hsum_c] at hodd; omega
    have hlne : l ≠ [] := by rintro rfl; simp at hodd_l
    have IHl := ih hlrev hval_l hodd_l
    obtain ⟨h, t, hpl⟩ : ∃ h t, phiO l = h :: t := by
      cases hpe : phiO l with
      | nil => exact absurd hpe (phiO_ne_nil l hlne)
      | cons h t => exact ⟨h, t, rfl⟩
    rw [phiO_cons_append, hpl]
    simp only [List.headI_cons, List.tail_cons]
    rw [psiO, ← hpl, IHl]; simp

/--
[phiO_valid](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/PalindromicCompositionsWithoutTwo.lean)
-/
@[path]
private lemma phiO_valid
  :
-- imply
  ∀ c : List ℕ, c.reverse = c → (∀ a ∈ c, a > 0 ∧ a ≠ 2) → Odd c.sum → (∀ p ∈ phiO c, p > 0) ∧ (∀ p ∈ (phiO c).tail, p ≠ 2) := by
-- proof
  intro c
  induction c using List.bidirectionalRecOn with
  | H0 => intro _ _ hodd; simp at hodd
  | H1 m =>
    intro _ _ hodd
    have hmo : Odd m := by simpa using hodd
    obtain ⟨s, hs⟩ := hmo
    simp only [phiO_singleton, List.mem_singleton, List.tail_cons, List.not_mem_nil]
    refine ⟨?_, ?_⟩
    ·
      rintro p rfl
      omega
    ·
      simp
  | Hn a l b ih =>
    intro hpal hval hodd
    have key : b :: (l.reverse ++ [a]) = a :: (l ++ [b]) := by
      conv_rhs => rw [← hpal]; simp
    rw [List.cons.injEq] at key
    obtain ⟨hba, hll⟩ := key
    subst hba
    have hlrev : l.reverse = l := by simpa using hll
    have hval_l : ∀ x ∈ l, x > 0 ∧ x ≠ 2 := fun x hx => hval x (by simp [hx])
    have hodd_l : Odd l.sum := by
      have hsum_c : (b :: (l ++ [b])).sum = l.sum + 2 * b := by
        simp only [List.sum_cons, List.sum_append, List.sum_nil]; omega
      rw [Nat.odd_iff] at hodd ⊢
      rw [hsum_c] at hodd; omega
    have hlne : l ≠ [] := by rintro rfl; simp at hodd_l
    obtain ⟨IHpos, IHtail⟩ := ih hlrev hval_l hodd_l
    obtain ⟨h, t, hpl⟩ : ∃ h t, phiO l = h :: t := by
      cases hpe : phiO l with
      | nil => exact absurd hpe (phiO_ne_nil l hlne)
      | cons h t => exact ⟨h, t, rfl⟩
    have hb2 := hval b (by simp)
    rw [phiO_cons_append, hpl]
    simp only [List.headI_cons, List.tail_cons, List.mem_cons]
    refine ⟨?_, ?_⟩
    ·
      rintro p (rfl | rfl | hp)
      ·
        exact IHpos p (by rw [hpl]; simp)
      ·
        exact hb2.1
      ·
        exact IHpos p (by rw [hpl]; simp [hp])
    ·
      rintro p (rfl | hp)
      ·
        exact hb2.2
      ·
        exact IHtail p (by rw [hpl]; simpa using hp)

/--
[finite_S](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/PalindromicCompositionsWithoutTwo.lean)
-/
@[path]
private lemma finite_S
-- given
  (m : ℕ) :
-- imply
  {d : List ℕ | (∀ p ∈ d, p > 0) ∧ d.sum = m}.Finite := by
-- proof
  apply Set.Finite.subset (Set.finite_range (fun c : Composition m => c.blocks))
  intro d hd
  obtain ⟨hpos, hsum⟩ := hd
  exact ⟨⟨d, fun {i} hi => hpos i hi, hsum⟩, rfl⟩

/--
[compSet'_sub_S](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/PalindromicCompositionsWithoutTwo.lean)
-/
@[path]
private lemma compSet'_sub_S
-- given
  (m : ℕ) :
-- imply
  Nat.compSet' m ⊆ {d : List ℕ | (∀ p ∈ d, p > 0) ∧ d.sum = m} :=
-- proof
  fun _ hd => ⟨hd.1, hd.2.2⟩

/--
[compSet_sub_S](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/PalindromicCompositionsWithoutTwo.lean)
-/
@[path]
private lemma compSet_sub_S
-- given
  (m : ℕ) :
-- imply
  compSet m ⊆ {d : List ℕ | (∀ p ∈ d, p > 0) ∧ d.sum = m} :=
-- proof
  fun _ hd => ⟨fun p hp => (hd.1 p hp).1, hd.2⟩

/--
[phiO_sum](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/PalindromicCompositionsWithoutTwo.lean)
-/
@[path]
private lemma phiO_sum
  {c : List ℕ}
  {k : ℕ}
-- given
  (h₀ : c ∈ palSet (2 * k + 1)) :
-- imply
  (phiO c).sum = k + 1 := by
-- proof
  simp only [palSet, Set.mem_ofPred_eq] at h₀
  obtain ⟨hval, hsum, hrev⟩ := h₀
  have hne : c ≠ [] := by rintro rfl; simp at hsum
  have hodd : Odd c.sum := ⟨k, by rw [hsum]⟩
  have hpv := (phiO_valid c hrev hval hodd).1
  have h1 := psiO_sum (phiO c) hpv (phiO_ne_nil c hne)
  rw [psiO_phiO c hrev hval hodd] at h1
  obtain ⟨h, t, he⟩ : ∃ h t, phiO c = h :: t := by
    cases hpe : phiO c with
    | nil => exact absurd hpe (phiO_ne_nil c hne)
    | cons h t => exact ⟨h, t, rfl⟩
  have hpos : 1 ≤ (phiO c).sum := by
    rw [he, List.sum_cons]; have := hpv h (by rw [he]; simp); omega
  omega

/--
[conj2a](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/PalindromicCompositionsWithoutTwo.lean)
-/
@[path]
private lemma conj2a
-- given
  (k : ℕ) :
-- imply
  (palSet (2 * k + 1)).ncard = (Nat.compSet' (k + 1)).ncard := by
-- proof
  have hli : Set.LeftInvOn phiO psiO (Nat.compSet' (k + 1)) := by
    intro d hd
    simp only [Nat.compSet', Set.mem_ofPred_eq] at hd
    exact phiO_psiO d hd.1 (by rintro rfl; simp at hd)
  rw [← Set.InjOn.ncard_image hli.injOn]
  congr 1
  ext c
  simp only [Set.mem_image, Nat.compSet', palSet, Set.mem_ofPred_eq]
  constructor
  ·
    rintro ⟨hval, hsum, hrev⟩
    have hodd : Odd c.sum := ⟨k, by rw [hsum]⟩
    have hpv := phiO_valid c hrev hval hodd
    refine ⟨phiO c, ⟨hpv.1, hpv.2, ?_⟩, psiO_phiO c hrev hval hodd⟩
    exact phiO_sum (by simp only [palSet, Set.mem_ofPred_eq]; exact ⟨hval, hsum, hrev⟩)
  ·
    rintro ⟨d, ⟨hpos, htail, hsum⟩, rfl⟩
    have hne : d ≠ [] := by rintro rfl; simp at hsum
    refine ⟨psiO_valid d hpos htail hne, ?_, psiO_reverse d⟩
    rw [psiO_sum d hpos hne, hsum]; omega

/--
[conj2b](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/PalindromicCompositionsWithoutTwo.lean)
-/
@[path]
private lemma conj2b
-- given
  (k : ℕ) :
-- imply
  (Nat.compSet' (k + 1)).ncard = (compSet (k + 1)).ncard + (Nat.head2Set k).ncard := by
-- proof
  have hsplit : Nat.compSet' (k + 1) = compSet (k + 1) ∪ Nat.head2Set k := by
    ext d
    simp only [compSet, Nat.compSet', Nat.head2Set, Set.mem_ofPred_eq, Set.mem_union]
    constructor
    ·
      rintro ⟨hpos, htail, hsum⟩
      if h2 : d.headI = 2 then
        right
        exact ⟨⟨hpos, htail, hsum⟩, h2⟩
      else
        left
        refine ⟨fun p hp => ⟨hpos p hp, ?_⟩, hsum⟩
        cases d with
        | nil => simp at hp
        | cons a t =>
          obtain rfl | hp := List.mem_cons.mp hp
          ·
            simpa using h2
          ·
            exact htail p (by simpa using hp)
    ·
      rintro (⟨hval, hsum⟩ | ⟨hmem, _⟩)
      ·
        exact ⟨fun p hp => (hval p hp).1, fun p hp => (hval p (List.tail_subset d hp)).2, hsum⟩
      ·
        exact hmem
  have hdisj : Disjoint (compSet (k + 1)) (Nat.head2Set k) := by
    rw [Set.disjoint_left]
    rintro d hd hd2
    simp only [compSet, Set.mem_ofPred_eq] at hd
    simp only [Nat.head2Set, Set.mem_ofPred_eq] at hd2
    cases d with
    | nil => obtain ⟨_, hs⟩ := hd; simp at hs
    | cons a t =>
      have hne2 := (hd.1 a (by simp)).2
      simp only [List.headI_cons] at hd2
      exact hne2 hd2.2
  have hfin1 : (compSet (k + 1)).Finite := (finite_S (k + 1)).subset (compSet_sub_S (k + 1))
  have hfin2 : (Nat.head2Set k).Finite :=
    (finite_S (k + 1)).subset (fun d hd => compSet'_sub_S (k + 1) hd.1)
  rw [hsplit, Set.ncard_union_eq hdisj hfin1 hfin2]

/--
[head2_empty](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/PalindromicCompositionsWithoutTwo.lean)
-/
@[path]
private lemma head2_empty
  :
-- imply
  Nat.head2Set 0 = ∅ := by
-- proof
  ext d
  simp only [Nat.head2Set, Nat.compSet', Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨hpos, _, hsum⟩, hhead⟩
  cases d with
  | nil => simp at hhead
  | cons a t =>
    simp only [List.headI_cons] at hhead
    subst hhead
    simp only [List.sum_cons] at hsum
    omega

/--
[head2_bij](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/PalindromicCompositionsWithoutTwo.lean)
-/
@[path]
private lemma head2_bij
  {k : ℕ}
-- given
  (h₀ : k ≥ 1) :
-- imply
  (Nat.head2Set k).ncard = (compSet (k - 1)).ncard := by
-- proof
  have hsub : k - 1 + 1 = k := Nat.sub_add_cancel h₀
  have hinj : Set.InjOn List.tail (Nat.head2Set k) := by
    intro d1 hd1 d2 hd2 heq
    simp only [Nat.head2Set, Set.mem_ofPred_eq] at hd1 hd2
    have e1 : d1 = 2 :: d1.tail := by
      cases d1 with
      | nil => simp at hd1
      | cons a t => simp only [List.headI_cons] at hd1; simp [hd1.2]
    have e2 : d2 = 2 :: d2.tail := by
      cases d2 with
      | nil => simp at hd2
      | cons a t => simp only [List.headI_cons] at hd2; simp [hd2.2]
    rw [e1, e2, heq]
  rw [← Set.InjOn.ncard_image hinj]
  congr 1
  ext t
  simp only [Set.mem_image, Nat.head2Set, compSet, Nat.compSet', Set.mem_ofPred_eq]
  constructor
  ·
    rintro ⟨d, ⟨⟨hpos, htail, hsum⟩, hhead⟩, rfl⟩
    cases d with
    | nil => simp at hhead
    | cons a s =>
      simp only [List.headI_cons] at hhead; subst hhead
      simp only [List.tail_cons, List.sum_cons] at *
      refine ⟨fun p hp => ⟨hpos p (by simp [hp]), htail p hp⟩, by omega⟩
  ·
    rintro ⟨hval, hsum⟩
    refine ⟨2 :: t, ⟨⟨?_, ?_, ?_⟩, rfl⟩, rfl⟩
    ·
      intro p hp
      obtain rfl | hp := List.mem_cons.mp hp
      ·
        omega
      ·
        exact (hval p hp).1
    ·
      intro p hp
      simp only [List.tail_cons] at hp
      exact (hval p hp).2
    ·
      simp only [List.sum_cons]
      omega

/--
[fin_compSet'](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/PalindromicCompositionsWithoutTwo.lean)
-/
@[path]
private lemma fin_compSet'
-- given
  (m : ℕ) :
-- imply
  (Nat.compSet' m).Finite :=
-- proof
  (finite_S m).subset (fun _ hd => ⟨hd.1, hd.2.2⟩)

/--
[fin_compSet](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/PalindromicCompositionsWithoutTwo.lean)
-/
@[path]
private lemma fin_compSet
-- given
  (m : ℕ) :
-- imply
  (compSet m).Finite :=
-- proof
  (finite_S m).subset (fun _ hd => ⟨fun p hp => (hd.1 p hp).1, hd.2⟩)

/--
[R1](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/PalindromicCompositionsWithoutTwo.lean)
-/
@[path]
private lemma R1
-- given
  (m : ℕ) :
-- imply
  (Nat.compSet' (m+2)).ncard = (compSet (m+1)).ncard + (Nat.compSet' (m+1)).ncard := by
-- proof
  set A := {d ∈ Nat.compSet' (m+2) | d.headI = 1} with hA
  set B := {d ∈ Nat.compSet' (m+2) | d.headI ≥ 2} with hB
  have hsplit : Nat.compSet' (m+2) = A ∪ B := by
    ext d
    simp only [hA, hB, Set.mem_ofPred_eq, Set.mem_union]
    constructor
    ·
      intro hd
      obtain ⟨a, t, rfl⟩ : ∃ a t, d = a :: t := by
        cases d with
        | nil => obtain ⟨-, -, hs⟩ := hd; simp only [List.sum_nil] at hs; omega
        | cons a t => exact ⟨a, t, rfl⟩
      have ha : a > 0 := hd.1 a (by simp)
      simp only [List.headI_cons]
      obtain h | h := Nat.lt_or_ge a 2
      ·
        left
        exact ⟨hd, by omega⟩
      ·
        right
        exact ⟨hd, h⟩
    ·
      rintro (⟨hd, _⟩ | ⟨hd, _⟩) <;> exact hd
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]; rintro d ⟨_, h1⟩ ⟨_, h2⟩; omega
  have hfinA : A.Finite := (fin_compSet' (m+2)).subset (fun d hd => hd.1)
  have hfinB : B.Finite := (fin_compSet' (m+2)).subset (fun d hd => hd.1)
  rw [hsplit, Set.ncard_union_eq hdisj hfinA hfinB]
  congr 1
  ·
    rw [← Set.InjOn.ncard_image (f := List.tail) _]
    ·
      congr 1
      ext t
      simp only [hA, Set.mem_image, Set.mem_ofPred_eq, compSet, Nat.compSet']
      constructor
      ·
        rintro ⟨d, ⟨⟨hpos, htail, hsum⟩, hhead⟩, rfl⟩
        obtain ⟨a, s, rfl⟩ : ∃ a s, d = a :: s := by
          cases d with | nil => simp at hhead | cons a s => exact ⟨a, s, rfl⟩
        simp only [List.headI_cons] at hhead; subst hhead
        simp only [List.tail_cons, List.sum_cons] at *
        exact ⟨fun p hp => ⟨hpos p (List.mem_cons_of_mem _ hp), htail p hp⟩, by omega⟩
      ·
        rintro ⟨hval, hsum⟩
        refine ⟨1 :: t, ⟨⟨?_, ?_, ?_⟩, rfl⟩, rfl⟩
        ·
          intro p hp
          obtain rfl | hp := List.mem_cons.mp hp
          ·
            omega
          ·
            exact (hval p hp).1
        ·
          intro p hp
          simp only [List.tail_cons] at hp
          exact (hval p hp).2
        ·
          simp only [List.sum_cons]
          omega
    ·
      rintro d1 ⟨hd1, h1⟩ d2 ⟨hd2, h2⟩ heq
      obtain ⟨a1, s1, rfl⟩ : ∃ a s, d1 = a :: s := by
        cases d1 with | nil => simp at h1 | cons a s => exact ⟨a, s, rfl⟩
      obtain ⟨a2, s2, rfl⟩ : ∃ a s, d2 = a :: s := by
        cases d2 with | nil => simp at h2 | cons a s => exact ⟨a, s, rfl⟩
      simp only [List.headI_cons] at h1 h2; subst h1; subst h2
      simp only [List.tail_cons] at heq; rw [heq]
  ·
    rw [← Set.InjOn.ncard_image (f := fun d => (d.headI - 1) :: d.tail) _]
    ·
      congr 1
      ext s
      simp only [hB, Set.mem_image, Set.mem_ofPred_eq, Nat.compSet']
      constructor
      ·
        rintro ⟨d, ⟨⟨hpos, htail, hsum⟩, hh⟩, rfl⟩
        obtain ⟨a, u, rfl⟩ : ∃ a u, d = a :: u := by
          cases d with | nil => simp at hh | cons a u => exact ⟨a, u, rfl⟩
        simp only [List.headI_cons, List.tail_cons] at *
        refine ⟨fun p hp => ?_, fun p hp => ?_, ?_⟩
        ·
          obtain rfl | hp := List.mem_cons.mp hp
          ·
            omega
          ·
            exact hpos p (List.mem_cons_of_mem _ hp)
        ·
          exact htail p hp
        ·
          simp only [List.sum_cons] at hsum ⊢
          omega
      ·
        rintro ⟨hpos, htail, hsum⟩
        obtain ⟨b, u, rfl⟩ : ∃ b u, s = b :: u := by
          cases s with | nil => simp only [List.sum_nil] at hsum; omega | cons b u => exact
            ⟨b, u, rfl⟩
        simp only [List.sum_cons] at hsum
        have hb : b > 0 := hpos b (by simp)
        refine ⟨(b + 1) :: u, ⟨⟨fun p hp => ?_, fun p hp => ?_, ?_⟩, ?_⟩, ?_⟩
        ·
          obtain rfl | hp := List.mem_cons.mp hp
          ·
            omega
          ·
            exact hpos p (List.mem_cons_of_mem _ hp)
        ·
          simp only [List.tail_cons] at hp ⊢
          exact htail p hp
        ·
          rw [List.sum_cons]
          omega
        ·
          rw [List.headI_cons]
          omega
        ·
          rw [List.headI_cons, List.tail_cons]
          simp
    ·
      rintro d1 ⟨hd1, h1⟩ d2 ⟨hd2, h2⟩ heq
      obtain ⟨a1, u1, rfl⟩ : ∃ a u, d1 = a :: u := by
        cases d1 with | nil => simp at h1 | cons a u => exact ⟨a, u, rfl⟩
      obtain ⟨a2, u2, rfl⟩ : ∃ a u, d2 = a :: u := by
        cases d2 with | nil => simp at h2 | cons a u => exact ⟨a, u, rfl⟩
      simp only [List.headI_cons, List.tail_cons, List.cons.injEq] at heq h1 h2
      obtain ⟨hh, ht⟩ := heq
      rw [ht]; congr 1; omega

/--
[R3](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/PalindromicCompositionsWithoutTwo.lean)
-/
@[path]
private lemma R3
-- given
  (m : ℕ) :
-- imply
  (compSet (m+3)).ncard = (compSet (m+2)).ncard + (Nat.compSet' (m+1)).ncard := by
-- proof
  set A := {d ∈ compSet (m+3) | d.headI = 1} with hA
  set B := {d ∈ compSet (m+3) | d.headI ≥ 3} with hB
  have hsplit : compSet (m+3) = A ∪ B := by
    ext d
    simp only [hA, hB, Set.mem_ofPred_eq, Set.mem_union]
    constructor
    ·
      intro hd
      obtain ⟨a, t, rfl⟩ : ∃ a t, d = a :: t := by
        cases d with
        | nil => obtain ⟨-, hs⟩ := hd; simp only [List.sum_nil] at hs; omega
        | cons a t => exact ⟨a, t, rfl⟩
      have ha := hd.1 a (by simp)
      simp only [List.headI_cons]
      obtain h | h := Nat.lt_or_ge a 3
      ·
        left
        refine ⟨hd, by omega⟩
      ·
        right
        exact ⟨hd, h⟩
    ·
      rintro (⟨hd, _⟩ | ⟨hd, _⟩) <;> exact hd
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]; rintro d ⟨_, h1⟩ ⟨_, h2⟩; omega
  have hfinA : A.Finite := (fin_compSet (m+3)).subset (fun d hd => hd.1)
  have hfinB : B.Finite := (fin_compSet (m+3)).subset (fun d hd => hd.1)
  rw [hsplit, Set.ncard_union_eq hdisj hfinA hfinB]
  congr 1
  ·
    rw [← Set.InjOn.ncard_image (f := List.tail) _]
    ·
      congr 1
      ext t
      simp only [hA, Set.mem_image, Set.mem_ofPred_eq, compSet]
      constructor
      ·
        rintro ⟨d, ⟨⟨hval, hsum⟩, hhead⟩, rfl⟩
        obtain ⟨a, s, rfl⟩ : ∃ a s, d = a :: s := by
          cases d with | nil => simp at hhead | cons a s => exact ⟨a, s, rfl⟩
        simp only [List.headI_cons] at hhead; subst hhead
        simp only [List.tail_cons, List.sum_cons] at *
        exact ⟨fun p hp => hval p (List.mem_cons_of_mem _ hp), by omega⟩
      ·
        rintro ⟨hval, hsum⟩
        refine ⟨1 :: t, ⟨⟨?_, ?_⟩, rfl⟩, rfl⟩
        ·
          intro p hp
          obtain rfl | hp := List.mem_cons.mp hp
          ·
            exact ⟨one_pos, by omega⟩
          ·
            exact hval p hp
        ·
          simp only [List.sum_cons]
          omega
    ·
      rintro d1 ⟨hd1, h1⟩ d2 ⟨hd2, h2⟩ heq
      obtain ⟨a1, s1, rfl⟩ : ∃ a s, d1 = a :: s := by
        cases d1 with | nil => simp at h1 | cons a s => exact ⟨a, s, rfl⟩
      obtain ⟨a2, s2, rfl⟩ : ∃ a s, d2 = a :: s := by
        cases d2 with | nil => simp at h2 | cons a s => exact ⟨a, s, rfl⟩
      simp only [List.headI_cons] at h1 h2; subst h1; subst h2
      simp only [List.tail_cons] at heq; rw [heq]
  ·
    rw [← Set.InjOn.ncard_image (f := fun d => (d.headI - 2) :: d.tail) _]
    ·
      congr 1
      ext s
      simp only [hB, Set.mem_image, Set.mem_ofPred_eq, compSet, Nat.compSet']
      constructor
      ·
        rintro ⟨d, ⟨⟨hval, hsum⟩, hh⟩, rfl⟩
        obtain ⟨a, u, rfl⟩ : ∃ a u, d = a :: u := by
          cases d with | nil => simp at hh | cons a u => exact ⟨a, u, rfl⟩
        simp only [List.headI_cons, List.tail_cons] at *
        refine ⟨fun p hp => ?_, fun p hp => ?_, ?_⟩
        ·
          obtain rfl | hp := List.mem_cons.mp hp
          ·
            omega
          ·
            exact (hval p (List.mem_cons_of_mem _ hp)).1
        ·
          exact (hval p (List.mem_cons_of_mem _ hp)).2
        ·
          simp only [List.sum_cons] at hsum ⊢
          omega
      ·
        rintro ⟨hpos, htail, hsum⟩
        obtain ⟨b, u, rfl⟩ : ∃ b u, s = b :: u := by
          cases s with | nil => simp only [List.sum_nil] at hsum; omega | cons b u => exact
            ⟨b, u, rfl⟩
        simp only [List.sum_cons] at hsum
        have hb : b > 0 := hpos b (by simp)
        refine ⟨(b + 2) :: u, ⟨⟨fun p hp => ?_, ?_⟩, ?_⟩, ?_⟩
        ·
          obtain rfl | hp := List.mem_cons.mp hp
          ·
            exact ⟨by omega, by omega⟩
          ·
            refine ⟨hpos p (List.mem_cons_of_mem _ hp), ?_⟩
            exact htail p (by simpa using hp)
        ·
          simp only [List.sum_cons]
          omega
        ·
          simp only [List.headI_cons]
          omega
        ·
          simp only [List.headI_cons, List.tail_cons, Nat.add_sub_cancel]
    ·
      rintro d1 ⟨hd1, h1⟩ d2 ⟨hd2, h2⟩ heq
      obtain ⟨a1, u1, rfl⟩ : ∃ a u, d1 = a :: u := by
        cases d1 with | nil => simp at h1 | cons a u => exact ⟨a, u, rfl⟩
      obtain ⟨a2, u2, rfl⟩ : ∃ a u, d2 = a :: u := by
        cases d2 with | nil => simp at h2 | cons a u => exact ⟨a, u, rfl⟩
      simp only [List.headI_cons, List.tail_cons, List.cons.injEq] at heq h1 h2
      obtain ⟨hh, ht⟩ := heq
      rw [ht]; congr 1; omega

/--
[compSet_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/PalindromicCompositionsWithoutTwo.lean)
-/
@[path]
private lemma compSet_one
  :
-- imply
  (compSet 1).ncard = 1 := by
-- proof
  convert Set.ncard_singleton ([1] : List ℕ)
  ext c
  simp only [compSet, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  ·
    rintro ⟨hval, hsum⟩
    obtain _ | ⟨a, t⟩ := c
    ·
      simp at hsum
    ·
      have ha := (hval a (by simp)).1
      obtain _ | ⟨b, s⟩ := t
      ·
        simp only [List.sum_cons, List.sum_nil] at hsum
        have : a = 1 := by omega
        subst this; rfl
      ·
        exfalso
        have hb := (hval b (by simp)).1
        simp only [List.sum_cons] at hsum; omega
  ·
    rintro rfl
    refine ⟨fun a ha => ?_, by simp⟩
    simp only [List.mem_singleton] at ha; omega

/--
[compSet'_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/PalindromicCompositionsWithoutTwo.lean)
-/
@[path]
private lemma compSet'_one
  :
-- imply
  (Nat.compSet' 1).ncard = 1 := by
-- proof
  convert Set.ncard_singleton ([1] : List ℕ)
  ext c
  simp only [Nat.compSet', Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  ·
    rintro ⟨hpos, _, hsum⟩
    obtain _ | ⟨a, t⟩ := c
    ·
      simp at hsum
    ·
      have ha := hpos a (by simp)
      obtain _ | ⟨b, s⟩ := t
      ·
        simp only [List.sum_cons, List.sum_nil] at hsum
        have : a = 1 := by omega
        subst this; rfl
      ·
        exfalso
        have hb := hpos b (by simp)
        simp only [List.sum_cons] at hsum; omega
  ·
    rintro rfl
    refine ⟨fun a ha => ?_, by simp, by simp⟩
    simp only [List.mem_singleton] at ha; omega

/--
[compSet_two](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/PalindromicCompositionsWithoutTwo.lean)
-/
@[path]
private lemma compSet_two
  :
-- imply
  (compSet 2).ncard = 1 := by
-- proof
  convert Set.ncard_singleton ([1, 1] : List ℕ)
  ext c
  simp only [compSet, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  ·
    rintro ⟨hval, hsum⟩
    obtain _ | ⟨a, t⟩ := c
    ·
      simp at hsum
    ·
      have ha := hval a (by simp)
      obtain _ | ⟨b, s⟩ := t
      ·
        exfalso
        simp only [List.sum_cons, List.sum_nil] at hsum
        omega
      ·
        have hb := hval b (by simp)
        obtain _ | ⟨e, r⟩ := s
        ·
          simp only [List.sum_cons, List.sum_nil] at hsum
          have hA : a = 1 := by omega
          have hB : b = 1 := by omega
          subst hA; subst hB; rfl
        ·
          exfalso
          have he := hval e (by simp)
          simp only [List.sum_cons] at hsum; omega
  ·
    rintro rfl
    refine ⟨fun a ha => ?_, by simp⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    obtain rfl | rfl := ha <;> omega

/--
[palindromic_compositions_without_two](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/PalindromicCompositionsWithoutTwo.lean)
-/
@[path]
private lemma main
  :
-- imply
  let C (m : ℤ) : ℕ := if m ≥ 0 then
    Set.ncard {c : List ℕ | (∀ a ∈ c, a > 0 ∧ a ≠ 2) ∧ c.sum = m.toNat} else 0
  let P (n : ℕ) : ℕ := Set.ncard {c : List ℕ |
    (∀ a ∈ c, a > 0 ∧ a ≠ 2) ∧ c.sum = n ∧ c.reverse = c}
  (∀ k : ℕ, P (2 * k) = C ((k : ℤ) + 1)) ∧
    (∀ k : ℕ, P (2 * k + 1) = C ((k : ℤ) + 1) + C ((k : ℤ) - 1)) ∧
    (1 - PowerSeries.X² - PowerSeries.X³) * PowerSeries.mk (fun n : ℕ => (P n : ℤ)) = 1 + PowerSeries.X := by
-- proof
  intro C P
  refine ⟨fun k => ?_, ?_, ?_⟩
  ·
    -- conjunct 1
    have hC : C ((k : ℤ) + 1) = (compSet (k + 1)).ncard := by
      change (if (0:ℤ) ≤ (k : ℤ) + 1 then
        Set.ncard {c : List ℕ | (∀ a ∈ c, a > 0 ∧ a ≠ 2) ∧ c.sum = ((k : ℤ) + 1).toNat}
        else 0) = _
      rw [ite_eq_left (by positivity)]
      rfl
    change (palSet (2 * k)).ncard = C ((k : ℤ) + 1)
    rw [hC]
    exact conj1 k
  ·
    -- conjunct 2
    intro k
    have hC1 : C ((k : ℤ) + 1) = (compSet (k + 1)).ncard := by
      change (if (0:ℤ) ≤ (k : ℤ) + 1 then
        Set.ncard {c : List ℕ | (∀ a ∈ c, a > 0 ∧ a ≠ 2) ∧ c.sum = ((k : ℤ) + 1).toNat}
        else 0) = _
      rw [ite_eq_left (by positivity)]; rfl
    have hCm1 : C ((k : ℤ) - 1) = (Nat.head2Set k).ncard := by
      obtain rfl | hk := Nat.eq_zero_or_pos k
      ·
        change (if (0:ℤ) ≤ (0 : ℤ) - 1 then _ else 0) = _
        rw [ite_eq_right (by norm_num), head2_empty, Set.ncard_empty]
      ·
        change (if (0:ℤ) ≤ (k : ℤ) - 1 then
        Set.ncard {c : List ℕ | (∀ a ∈ c, a > 0 ∧ a ≠ 2) ∧ c.sum = ((k : ℤ) - 1).toNat}
        else 0) = _
        rw [ite_eq_left (by omega)]
        have htn : ((k : ℤ) - 1).toNat = k - 1 := by omega
        rw [htn, head2_bij hk]
        rfl
    change (palSet (2 * k + 1)).ncard = C ((k : ℤ) + 1) + C ((k : ℤ) - 1)
    rw [hC1, hCm1, conj2a k, conj2b k]
  ·
    -- conjunct 3
    have hPe : ∀ k, P (2 * k) = (compSet (k + 1)).ncard := fun k => conj1 k
    have hPo : ∀ k, P (2 * k + 1) = (Nat.compSet' (k + 1)).ncard := fun k => conj2a k
    have hrec : ∀ n, P (n + 3) = P (n + 1) + P n := by
      intro n
      obtain ⟨k, hk⟩ | ⟨k, hk⟩ := Nat.even_or_odd n
      ·
        subst hk
        have e3 : k + k + 3 = 2 * (k + 1) + 1 := by ring
        have e1 : k + k + 1 = 2 * k + 1 := by ring
        have e0 : k + k = 2 * k := by ring
        rw [e3, e1, e0, hPo (k + 1), hPo k, hPe k, R1 k]; ring
      ·
        subst hk
        have e3 : 2 * k + 1 + 3 = 2 * (k + 2) := by ring
        have e1 : 2 * k + 1 + 1 = 2 * (k + 1) := by ring
        rw [e3, e1, hPe (k + 2), hPe (k + 1), hPo k, R3 k]
    have hf0 : P 0 = 1 := by have := hPe 0; simpa [compSet_one] using this
    have hf1 : P 1 = 1 := by have := hPo 0; simpa [compSet'_one] using this
    have hf2 : P 2 = P 0 := by
      rw [show (2 : ℕ) = 2 * 1 by ring, hPe 1, compSet_two, hf0]
    set f : ℕ → ℤ := fun n => (P n : ℤ) with hf
    have g0 : f 0 = 1 := by simp [hf, hf0]
    have g1 : f 1 = 1 := by simp [hf, hf1]
    have g2 : f 2 = f 0 := by simp [hf, hf2]
    have grec : ∀ n, f (n + 3) = f (n + 1) + f n := by
      intro n; simp only [hf]; rw [hrec n]; push_cast; ring
    change (1 - PowerSeries.X² - PowerSeries.X³) * PowerSeries.mk f = 1 + PowerSeries.X
    ext n
    rw [sub_mul, sub_mul, one_mul]
    simp only [map_sub, map_add, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk,
      PowerSeries.coeff_one, PowerSeries.coeff_X]
    match n with
    | 0 => simp [g0]
    | 1 => simp [g1]
    | 2 => simp; omega
    | (j + 3) =>
      simp only [Nat.add_sub_cancel]
      have := grec j
      norm_num
      omega


-- created on 2026-10-20
-- updated on 2026-12-28
