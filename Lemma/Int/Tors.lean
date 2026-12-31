import Mathlib
import Initialize.Tactic.Attr.Basic
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open scoped BigOperators

universe u v

namespace AlgFAC

noncomputable def tors (G : Type) [AddCommGroup G] (N : ℕ) : ℕ := Nat.card {x : G // N • x = 0}

theorem tors_congr {G G' : Type} [AddCommGroup G] [AddCommGroup G'] (e : G ≃+ G') (N : ℕ) :
    tors G N = tors G' N := by
  unfold tors
  refine Nat.card_congr ⟨fun x => ⟨e x.1, by rw [← map_nsmul, x.2, map_zero]⟩,
    fun y => ⟨e.symm y.1, by rw [← map_nsmul, y.2, map_zero]⟩, fun x => ?_, fun y => ?_⟩
  · apply Subtype.ext; simp
  · apply Subtype.ext; simp

theorem tors_prod (G G' : Type) [AddCommGroup G] [AddCommGroup G'] (N : ℕ) :
    tors (G × G') N = tors G N * tors G' N := by
  unfold tors
  rw [← Nat.card_prod]
  refine Nat.card_congr ⟨fun x => (⟨x.1.1, (Prod.ext_iff.mp x.2).1⟩, ⟨x.1.2, (Prod.ext_iff.mp x.2).2⟩),
    fun y => ⟨(y.1.1, y.2.1), Prod.ext y.1.2 y.2.2⟩, fun x => rfl, fun y => rfl⟩

theorem tors_pi {ι : Type} [Fintype ι] (G : ι → Type) [∀ i, AddCommGroup (G i)] (N : ℕ) :
    tors (∀ i, G i) N = ∏ i, tors (G i) N := by
  unfold tors
  rw [← Nat.card_pi]
  refine Nat.card_congr ⟨fun x i => ⟨x.1 i, congrFun x.2 i⟩, fun y => ⟨fun i => (y i).1, funext fun i => (y i).2⟩,
    fun x => rfl, fun y => rfl⟩

theorem tors_zmod (n : ℕ) [NeZero n] (N : ℕ) : tors (ZMod n) N = Nat.gcd N n := by
  classical
  unfold tors

  let φ : ZMod n →+ ZMod n := nsmulAddMonoidHom N
  have hker : Nat.card {x : ZMod n // N • x = 0} = Nat.card φ.ker := by
    refine Nat.card_congr ⟨fun x => ⟨x.1, x.2⟩, fun y => ⟨y.1, y.2⟩, fun _ => rfl, fun _ => rfl⟩
  have hrange : φ.range = AddSubgroup.zmultiples ((N : ℕ) : ZMod n) := by
    ext x
    simp only [AddMonoidHom.mem_range, AddSubgroup.mem_zmultiples_iff, φ, nsmulAddMonoidHom_apply]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨(y.val : ℤ), by rw [zsmul_eq_mul, nsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val, mul_comm]⟩
    · rintro ⟨k, rfl⟩
      exact ⟨(k : ZMod n), by rw [nsmul_eq_mul, zsmul_eq_mul, mul_comm]⟩
  have h1 : Nat.card φ.ker * Nat.card φ.range = Nat.card (ZMod n) := by
    rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv, mul_comm,
      ← AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup]
  rw [hrange, Nat.card_zmultiples, ZMod.addOrderOf_coe _ (NeZero.ne n), Nat.card_zmod] at h1
  rw [hker]
  have hg : 0 < n.gcd N := Nat.gcd_pos_of_pos_left _ (NeZero.pos n)
  have hdiv : n / n.gcd N * n.gcd N = n := Nat.div_mul_cancel (Nat.gcd_dvd_left n N)
  have h₄ : 0 < n / n.gcd N := Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) (Nat.gcd_dvd_left n N)) hg
  rw [Nat.gcd_comm]
  have := h1

  nlinarith [this, hdiv]

theorem tors_pi_zmod {ι : Type} [Fintype ι] (n : ι → ℕ) [∀ i, NeZero (n i)] (N : ℕ) :
    tors (∀ i, ZMod (n i)) N = ∏ i, Nat.gcd N (n i) := by
  rw [tors_pi]
  simp_rw [tors_zmod]

end AlgFAC

namespace AlgFAC

theorem card_torsionBy_eq_tors (A : Type u) [AddCommGroup A] (N : ℕ) :
    Nat.card (Submodule.torsionBy ℤ A N) = Nat.card {x : A // N • x = 0} := by
  refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
  rw [Submodule.mem_torsionBy_iff, natCast_zsmul]

noncomputable def torsU (G : Type u) [AddCommGroup G] (N : ℕ) : ℕ := Nat.card {x : G // N • x = 0}

theorem torsU_congr {G : Type u} {G' : Type} [AddCommGroup G] [AddCommGroup G'] (e : G ≃+ G') (N : ℕ) :
    torsU G N = tors G' N := by
  unfold tors torsU
  refine Nat.card_congr ⟨fun x => ⟨e x.1, by rw [← map_nsmul, x.2, map_zero]⟩,
    fun y => ⟨e.symm y.1, by rw [← map_nsmul, y.2, map_zero]⟩, fun x => ?_, fun y => ?_⟩
  · apply Subtype.ext; simp
  · apply Subtype.ext; simp

theorem exists_pi_zmod (G : Type u) [AddCommGroup G] [Finite G] :
    ∃ (ι : Type) (_ : Fintype ι) (p : ι → ℕ) (_ : ∀ i, (p i).Prime) (e : ι → ℕ),
      Nonempty (G ≃+ ∀ i, ZMod (p i ^ e i)) := by
  classical
  obtain ⟨ι, hι, p, h₀, e, ⟨f⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite G
  exact ⟨ι, hι, p, h₀, e, ⟨f.trans (DirectSum.linearEquivFunOnFintype ℤ ι (fun i => ZMod (p i ^ e i))).toAddEquiv⟩⟩

section Match

variable {ι : Type} [Fintype ι] [DecidableEq ι] (p e : ι → ℕ)

def S (r k : ℕ) : ℕ := ∑ i, if p i = r then min k (e i) else 0

def cge (r k : ℕ) : ℕ := (Finset.univ.filter fun i => p i = r ∧ k ≤ e i).card

def ceq (r k : ℕ) : ℕ := (Finset.univ.filter fun i => p i = r ∧ e i = k).card

theorem prod_gcd_prime_pow (h₀ : ∀ i, (p i).Prime) (r : ℕ) (h₁ : r.Prime) (k : ℕ) :
    ∏ i, Nat.gcd (r ^ k) (p i ^ e i) = r ^ S p e r k := by
  unfold S
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : p i = r
  · rw [ite_eq_left h, h]
    rcases le_total k (e i) with h₃ | h₃
    · rw [min_eq_left h₃, Nat.gcd_eq_left (pow_dvd_pow r h₃)]
    · rw [min_eq_right h₃, Nat.gcd_eq_right (pow_dvd_pow r h₃)]
  · rw [ite_eq_right h, pow_zero]
    exact Nat.Coprime.pow _ _ ((Nat.coprime_primes h₁ (h₀ i)).mpr (Ne.symm h))

theorem S_succ (r k : ℕ) : S p e r (k + 1) = S p e r k + cge p e r (k + 1) := by
  unfold S cge
  rw [Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : p i = r
  · simp only [h, true_and, ite_true]
    by_cases h₃ : k + 1 ≤ e i
    · rw [ite_eq_left h₃, min_eq_left h₃, min_eq_left (Nat.le_of_succ_le h₃)]
    · have hle : e i ≤ k := Nat.lt_succ_iff.mp (Nat.lt_of_not_le h₃)
      rw [ite_eq_right h₃, add_zero, min_eq_right (Nat.le_succ_of_le hle), min_eq_right hle]
  · simp [h]

theorem cge_eq (r k : ℕ) : cge p e r k = ceq p e r k + cge p e r (k + 1) := by
  unfold cge ceq
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      rcases Nat.eq_or_lt_of_le h2 with h | h
      · exact Or.inl ⟨h1, h.symm⟩
      · exact Or.inr ⟨h1, h⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2 ▸ le_rfl⟩
      · exact ⟨h1, Nat.le_of_succ_le h2⟩
  · rw [Finset.disjoint_filter]
    rintro i - ⟨-, h⟩ ⟨-, h'⟩
    omega

end Match

section Match2

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (p e : ι → ℕ) (q f : κ → ℕ)

theorem ceq_eq_of_S_eq (r : ℕ) (h₂ : ∀ k, S p e r k = S q f r k) (k : ℕ) (h₃ : k ≥ 1) :
    ceq p e r k = ceq q f r k := by
  have hcge : ∀ k, k ≥ 1 → cge p e r k = cge q f r k := by
    intro k h₃
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have h1 := S_succ p e r k
    have h2 := S_succ q f r k
    rw [h₂ k, h₂ (k + 1)] at h1
    omega
  have h1 := cge_eq p e r k
  have h2 := cge_eq q f r k
  rw [hcge k h₃, hcge (k + 1) (by omega)] at h1
  omega

def piSubtypeAddEquiv {ι : Type} (A : ι → Type) [∀ i, AddCommGroup (A i)] (P : ι → Prop) [DecidablePred P]
    (hP : ∀ i, ¬ P i → Subsingleton (A i)) : (∀ i, A i) ≃+ (∀ i : {i // P i}, A i.1) where
  toFun x i := x i.1
  invFun y i := if h : P i then y ⟨i, h⟩ else 0
  left_inv x := by
    funext i
    by_cases h : P i
    · simp [h]
    · have := hP i h
      exact Subsingleton.elim _ _
  right_inv y := by
    funext i
    simp [i.2]
  map_add' x y := rfl

theorem nonempty_addEquiv_of_prod_gcd_eq (h₀ : ∀ i, (p i).Prime) (h₄ : ∀ j, (q j).Prime)
    (h : ∀ N : ℕ, ∏ i, Nat.gcd N (p i ^ e i) = ∏ j, Nat.gcd N (q j ^ f j)) :
    Nonempty ((∀ i, ZMod (p i ^ e i)) ≃+ (∀ j, ZMod (q j ^ f j))) := by
  classical

  have h₂ : ∀ r, r.Prime → ∀ k, S p e r k = S q f r k := by
    intro r h₁ k
    have := h (r ^ k)
    rw [prod_gcd_prime_pow p e h₀ r h₁, prod_gcd_prime_pow q f h₄ r h₁] at this
    exact Nat.pow_right_injective h₁.two_le this
  have hceq : ∀ r k, r.Prime → k ≥ 1 → ceq p e r k = ceq q f r k :=
    fun r k h₁ h₃ => ceq_eq_of_S_eq p e q f r (h₂ r h₁) k h₃

  let I₁ := {i : ι // e i ≠ 0}
  let J₁ := {j : κ // f j ≠ 0}
  let key : I₁ → ℕ × ℕ := fun i => (p i.1, e i.1)
  let key' : J₁ → ℕ × ℕ := fun j => (q j.1, f j.1)
  have hfib : ∀ c : ℕ × ℕ, Fintype.card {i : I₁ // key i = c} = Fintype.card {j : J₁ // key' j = c} := by
    rintro ⟨r, k⟩

    have eI : {i : I₁ // key i = (r, k)} ≃ {i : ι // p i = r ∧ e i = k ∧ e i ≠ 0} :=
      ⟨fun x => ⟨x.1.1, (Prod.ext_iff.mp x.2).1, (Prod.ext_iff.mp x.2).2, x.1.2⟩,
       fun y => ⟨⟨y.1, y.2.2.2⟩, Prod.ext y.2.1 y.2.2.1⟩, fun x => rfl, fun y => rfl⟩
    have eJ : {j : J₁ // key' j = (r, k)} ≃ {j : κ // q j = r ∧ f j = k ∧ f j ≠ 0} :=
      ⟨fun x => ⟨x.1.1, (Prod.ext_iff.mp x.2).1, (Prod.ext_iff.mp x.2).2, x.1.2⟩,
       fun y => ⟨⟨y.1, y.2.2.2⟩, Prod.ext y.2.1 y.2.2.1⟩, fun x => rfl, fun y => rfl⟩
    rw [Fintype.card_congr eI, Fintype.card_congr eJ, Fintype.card_subtype, Fintype.card_subtype]
    by_cases h₃ : k = 0
    · subst h₃
      rw [Finset.card_eq_zero.mpr, Finset.card_eq_zero.mpr] <;>
        simp
    by_cases h₁ : r.Prime
    · have h1 : (Finset.univ.filter fun i => p i = r ∧ e i = k ∧ e i ≠ 0) =
          Finset.univ.filter fun i => p i = r ∧ e i = k := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨a, b, _⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b, b ▸ h₃⟩⟩
      have h2 : (Finset.univ.filter fun j => q j = r ∧ f j = k ∧ f j ≠ 0) =
          Finset.univ.filter fun j => q j = r ∧ f j = k := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨a, b, _⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b, b ▸ h₃⟩⟩
      rw [h1, h2]
      exact hceq r k h₁ (Nat.one_le_iff_ne_zero.mpr h₃)
    · have h1 : (Finset.univ.filter fun i => p i = r ∧ e i = k ∧ e i ≠ 0) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun i _ hh => h₁ (by rw [← hh.1]; exact h₀ i)
      have h2 : (Finset.univ.filter fun j => q j = r ∧ f j = k ∧ f j ≠ 0) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun j _ hh => h₁ (by rw [← hh.1]; exact h₄ j)
      rw [h1, h2]
      rfl
  let σ : I₁ ≃ J₁ := Equiv.ofFiberEquiv (f := key) (g := key') fun c => Fintype.equivOfCardEq (hfib c)
  have hσ : ∀ i : I₁, key' (σ i) = key i := fun i => Equiv.ofFiberEquiv_map _ i
  have hnm : ∀ i : I₁, p i.1 ^ e i.1 = q (σ i).1 ^ f (σ i).1 := by
    intro i
    have := hσ i
    simp only [key, key', Prod.ext_iff] at this
    rw [this.1, this.2]

  have hsubI : ∀ i : ι, ¬ (e i ≠ 0) → Subsingleton (ZMod (p i ^ e i)) := by
    intro i hi
    rw [not_not] at hi
    rw [hi, pow_zero]
    infer_instance
  have hsubJ : ∀ j : κ, ¬ (f j ≠ 0) → Subsingleton (ZMod (q j ^ f j)) := by
    intro j hj
    rw [not_not] at hj
    rw [hj, pow_zero]
    infer_instance
  let E1 : (∀ i, ZMod (p i ^ e i)) ≃+ (∀ i : I₁, ZMod (p i.1 ^ e i.1)) :=
    piSubtypeAddEquiv (fun i => ZMod (p i ^ e i)) (fun i => e i ≠ 0) hsubI
  let E2 : (∀ i : I₁, ZMod (p i.1 ^ e i.1)) ≃+ (∀ i : I₁, ZMod (q (σ i).1 ^ f (σ i).1)) :=
    AddEquiv.piCongrRight fun i => (ZMod.ringEquivCongr (hnm i)).toAddEquiv
  let E3 : (∀ i : I₁, ZMod (q (σ i).1 ^ f (σ i).1)) ≃+ (∀ j : J₁, ZMod (q j.1 ^ f j.1)) :=
    (LinearEquiv.piCongrLeft ℤ (fun j : J₁ => ZMod (q j.1 ^ f j.1)) σ).toAddEquiv
  let E4 : (∀ j, ZMod (q j ^ f j)) ≃+ (∀ j : J₁, ZMod (q j.1 ^ f j.1)) :=
    piSubtypeAddEquiv (fun j => ZMod (q j ^ f j)) (fun j => f j ≠ 0) hsubJ
  exact ⟨E1.trans (E2.trans (E3.trans E4.symm))⟩

end Match2

end AlgFAC

open AlgFAC in
/--
[AddCommGroup_nonempty_addEquiv_of_forall_natCard_torsionBy_eq](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_AddCommGroup_nonempty_addEquiv_of_forall_natCard_torsionBy_eq.lean)
-/
@[path]
private lemma main
    (A : Type u) (B : Type v) [AddCommGroup A] [AddCommGroup B] [Finite A] [Finite B]
    (h : ∀ N : ℕ, Nat.card (Submodule.torsionBy ℤ A (N : ℤ)) = Nat.card (Submodule.torsionBy ℤ B (N : ℤ))) :
    Nonempty (A ≃+ B) := by
  classical
  obtain ⟨ι, hι, p, h₀, e, ⟨fA⟩⟩ := exists_pi_zmod A
  obtain ⟨κ, hκ, q, h₄, f, ⟨fB⟩⟩ := exists_pi_zmod B
  have : ∀ i, NeZero (p i ^ e i) := fun i => ⟨pow_ne_zero _ (h₀ i).ne_zero⟩
  have : ∀ j, NeZero (q j ^ f j) := fun j => ⟨pow_ne_zero _ (h₄ j).ne_zero⟩
  have hprof : ∀ N : ℕ, ∏ i, Nat.gcd N (p i ^ e i) = ∏ j, Nat.gcd N (q j ^ f j) := by
    intro N
    rw [← tors_pi_zmod, ← tors_pi_zmod, ← torsU_congr fA, ← torsU_congr fB]
    have := h N
    rwa [card_torsionBy_eq_tors, card_torsionBy_eq_tors] at this
  obtain ⟨E⟩ := nonempty_addEquiv_of_prod_gcd_eq p e q f h₀ h₄ hprof
  exact ⟨fA.trans (E.trans fB.symm)⟩

-- created on 2026-10-09
-- updated on 2026-12-31
