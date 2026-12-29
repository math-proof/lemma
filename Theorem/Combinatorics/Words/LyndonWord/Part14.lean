module
public import Def.Algebra.Lie.WittMultigradedValue
public import Def.Combinatorics.Words.PrimitiveWord
public import Mathlib.Data.List.Rotate
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Vector
public import Mathlib.Data.List.Lex
public import Mathlib.Data.List.PeriodicityLemma
public import Def.Combinatorics.Words.LyndonWord.Part14
open scoped BigOperators


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Words/LyndonWord.lean -/
/-
Authors: Adam Kiezun, Muse Spark 1.3, Codex
-/
/-!
# Lyndon words

This file defines finite Lyndon words and word content, and counts Lyndon words with prescribed
content using Witt's multigraded value.
-/
namespace MetaMathlibExt

private theorem sum_wittDegreePred {r : ℕ} (degree : Fin r → ℕ) (i : Fin r)
    (hi : 0 < degree i) :
    (∑ j, wittDegreePred degree i j) = (∑ j, degree j) - 1 := by
  rw [wittDegreePred, Finset.sum_update_of_mem (Finset.mem_univ i)]
  rw [Finset.sdiff_singleton_eq_erase]
  have hsum := Finset.sum_erase_add Finset.univ degree (Finset.mem_univ i)
  omega

private theorem card_wordsOfContent_eq_sum {r : ℕ} (degree : Fin r → ℕ)
    (hdegree : 0 < ∑ i, degree i) :
    Fintype.card (WordsOfContent degree) =
      ∑ i : WittPositiveLetter degree,
        Fintype.card (WordsOfContent (wittDegreePred degree i.1)) := by
  rw [Fintype.card_congr (wittWordsConsEquiv degree hdegree)]
  exact Fintype.card_sigma

private theorem sum_wittPositiveLetter {r : ℕ} (degree : Fin r → ℕ) :
    (∑ i : WittPositiveLetter degree, degree i.1) = ∑ i, degree i := by
  rw [← Finset.sum_subtype (Finset.univ.filter fun i => 0 < degree i) (by simp)]
  apply Finset.sum_subset (Finset.filter_subset (fun i => 0 < degree i) Finset.univ)
  intro i _ hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
  omega

private theorem prod_factorial_wittDegreePred {r : ℕ} (degree : Fin r → ℕ)
    (i : Fin r) (hi : 0 < degree i) :
    degree i * (∏ j, Nat.factorial (wittDegreePred degree i j)) =
      ∏ j, Nat.factorial (degree j) := by
  rw [wittDegreePred]
  have hfun : (fun j => Nat.factorial (Function.update degree i (degree i - 1) j)) =
    Function.update (fun j => Nat.factorial (degree j)) i (Nat.factorial (degree i - 1)) := by
    funext j
    by_cases hji : j = i
    · subst j
      simp
    · simp [hji]
  rw [hfun, Finset.prod_update_of_mem (Finset.mem_univ i)]
  rw [Finset.sdiff_singleton_eq_erase]
  rw [← Finset.prod_erase_mul Finset.univ (fun j => Nat.factorial (degree j))
    (Finset.mem_univ i)]
  have hsucc : degree i - 1 + 1 = degree i := by omega
  have hfac : Nat.factorial (degree i) = degree i * Nat.factorial (degree i - 1) := by
    calc
      Nat.factorial (degree i) = Nat.factorial (degree i - 1 + 1) :=
        congr_arg Nat.factorial hsucc.symm
      _ = (degree i - 1 + 1) * Nat.factorial (degree i - 1) :=
        Nat.factorial_succ (degree i - 1)
      _ = degree i * Nat.factorial (degree i - 1) := by rw [hsucc]
  rw [hfac]
  ac_rfl

private theorem prod_factorial_mul_multinomial_pred {r : ℕ} (degree : Fin r → ℕ)
    (i : Fin r) (hi : 0 < degree i) :
    (∏ j, Nat.factorial (degree j)) *
      Nat.multinomial Finset.univ (wittDegreePred degree i) =
      degree i * Nat.factorial ((∑ j, degree j) - 1) := by
  calc
    (∏ j, Nat.factorial (degree j)) *
      Nat.multinomial Finset.univ (wittDegreePred degree i) =
      (degree i * ∏ j, Nat.factorial (wittDegreePred degree i j)) *
        Nat.multinomial Finset.univ (wittDegreePred degree i) := by
          rw [prod_factorial_wittDegreePred degree i hi]
    _ = degree i * ((∏ j, Nat.factorial (wittDegreePred degree i j)) *
      Nat.multinomial Finset.univ (wittDegreePred degree i)) := by ac_rfl
    _ = degree i * Nat.factorial (∑ j, wittDegreePred degree i j) := by
      rw [Nat.multinomial_spec]
    _ = degree i * Nat.factorial ((∑ j, degree j) - 1) := by
      rw [sum_wittDegreePred degree i hi]

private theorem multinomial_eq_sum_pred {r : ℕ} (degree : Fin r → ℕ)
    (hdegree : 0 < ∑ i, degree i) :
    Nat.multinomial Finset.univ degree =
      ∑ i : WittPositiveLetter degree,
        Nat.multinomial Finset.univ (wittDegreePred degree i.1) := by
  apply Nat.mul_left_cancel (n := ∏ j, Nat.factorial (degree j)) (by positivity)
  rw [Nat.multinomial_spec]
  rw [Finset.mul_sum]
  conv_rhs =>
    rw [Finset.sum_congr rfl fun i _ =>
      prod_factorial_mul_multinomial_pred degree i.1 i.2]
    rw [← Finset.sum_mul, sum_wittPositiveLetter]
  let n := ∑ i, degree i
  have hsucc : n - 1 + 1 = n := by dsimp [n]; omega
  calc
    Nat.factorial n = Nat.factorial (n - 1 + 1) := congr_arg Nat.factorial hsucc.symm
    _ = (n - 1 + 1) * Nat.factorial (n - 1) := Nat.factorial_succ (n - 1)
    _ = n * Nat.factorial (n - 1) := by rw [hsucc]

private theorem card_wordsOfContent_eq_multinomial {r : ℕ}
    {degree : Fin r → ℕ} :
    Fintype.card (WordsOfContent degree) = Nat.multinomial Finset.univ degree := by
  induction hn : (∑ i, degree i) using Nat.strong_induction_on generalizing degree with
  | h n ih =>
    by_cases hn0 : n = 0
    · have hdegree : degree = fun _ => 0 := by
        funext i
        exact ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Nat.zero_le _).mp
          (hn.trans hn0)) i (Finset.mem_univ i)
      subst degree
      have hcard : Fintype.card (WordsOfContent (fun _ : Fin r => 0)) = 1 := by
        apply Fintype.card_eq_one_iff.mpr
        refine ⟨⟨[], by funext i; simp [wittWordContent]⟩, fun w => ?_⟩
        apply Subtype.ext
        apply List.eq_nil_of_length_eq_zero
        rw [← sum_wittWordContent, w.2]
        simp
      rw [hcard]
      simp [Nat.multinomial]
    · have hdegree : 0 < ∑ i, degree i := hn.symm ▸ Nat.pos_of_ne_zero hn0
      rw [card_wordsOfContent_eq_sum degree hdegree]
      rw [multinomial_eq_sum_pred degree hdegree]
      apply Finset.sum_congr rfl
      intro i _
      apply ih ((∑ j, degree j) - 1)
      · omega
      · exact sum_wittDegreePred degree i.1 i.2

private theorem card_primitiveWords_eq_mul_lyndonWords {r : ℕ}
    (degree : Fin r → ℕ) :
    Fintype.card (PrimitiveWordsOfContent degree) =
      (∑ i, degree i) * Fintype.card (LyndonWordsOfContent degree) := by
  rw [← Fintype.card_congr (wittLyndonRotationEquivPrimitive degree)]
  simp [mul_comm]

private theorem card_words_eq_sum_primitive {r : ℕ} (degree : Fin r → ℕ)
    (hdegree : 0 < ∑ i, degree i) :
    Fintype.card (WordsOfContent degree) =
      ∑ d ∈ Nat.divisors (Finset.univ.gcd degree),
        Fintype.card (PrimitiveWordsOfContent (fun i => degree i / d)) := by
  rw [Fintype.card_congr (wittWordsRootDataEquiv degree hdegree)]
  rw [Fintype.card_sigma]
  exact Finset.sum_attach (Nat.divisors (Finset.univ.gcd degree))
    (fun d => Fintype.card (PrimitiveWordsOfContent (fun i => degree i / d)))

private theorem wittGcd_div {r : ℕ} (degree : Fin r → ℕ) {k : ℕ}
    (hk : k ∣ Finset.univ.gcd degree) :
    Finset.univ.gcd (fun i => degree i / k) = Finset.univ.gcd degree / k := by
  apply Nat.dvd_antisymm
  · apply (Nat.dvd_div_iff_mul_dvd hk).2
    apply Finset.dvd_gcd
    intro i _
    have hkdi : k ∣ degree i := hk.trans (Finset.gcd_dvd (Finset.mem_univ i))
    have hdiv := Nat.mul_dvd_mul_left k
      (Finset.gcd_dvd (s := Finset.univ) (f := fun j => degree j / k)
        (Finset.mem_univ i))
    simpa [Nat.mul_div_cancel' hkdi] using hdiv
  · apply Finset.dvd_gcd
    intro i _
    have hkdi : k ∣ degree i := hk.trans (Finset.gcd_dvd (Finset.mem_univ i))
    exact (Nat.div_dvd_div_iff_right hk hkdi).2
      (Finset.gcd_dvd (Finset.mem_univ i))

private theorem wittSum_div_pos {r : ℕ} (degree : Fin r → ℕ)
    (hdegree : 0 < ∑ i, degree i) {k : ℕ} (hk0 : 0 < k)
    (hk : ∀ i, k ∣ degree i) : 0 < ∑ i, degree i / k := by
  obtain ⟨i, _, hi⟩ := Finset.sum_pos_iff.mp hdegree
  apply Finset.sum_pos_iff.mpr
  exact ⟨i, Finset.mem_univ i, Nat.div_pos (Nat.le_of_dvd hi (hk i)) hk0⟩

theorem card_primitiveWords_eq_moebius_sum {r : ℕ} (degree : Fin r → ℕ)
    (hdegree : 0 < ∑ i, degree i) :
    (Fintype.card (PrimitiveWordsOfContent degree) : ℤ) =
      ∑ d ∈ Nat.divisors (Finset.univ.gcd degree),
        ArithmeticFunction.moebius d *
          (Nat.multinomial Finset.univ (fun i => degree i / d) : ℤ) := by
  let g := Finset.univ.gcd degree
  let A : ℕ → ℤ := fun n =>
    Fintype.card (PrimitiveWordsOfContent (fun i => degree i / (g / n)))
  let C : ℕ → ℤ := fun n =>
    Fintype.card (WordsOfContent (fun i => degree i / (g / n)))
  have hg0 : g ≠ 0 := wittGcd_ne_zero degree hdegree
  have hgpos : 0 < g := Nat.pos_of_ne_zero hg0
  have hpremise : ∀ n > 0, n ∈ {n : ℕ | n ∣ g} →
      (∑ i ∈ n.divisors, A i) = C n := by
    intro n hn hnG
    let k := g / n
    let beta : Fin r → ℕ := fun i => degree i / k
    have hkG : k ∣ g := Nat.div_dvd_of_dvd hnG
    have hk0 : 0 < k := Nat.div_pos (Nat.le_of_dvd hgpos hnG) hn
    have hkdegree : ∀ i, k ∣ degree i := fun i =>
      hkG.trans (Finset.gcd_dvd (Finset.mem_univ i))
    have hbeta : 0 < ∑ i, beta i := wittSum_div_pos degree hdegree hk0 hkdegree
    have hgcdBeta : Finset.univ.gcd beta = n := by
      dsimp [beta]
      rw [wittGcd_div degree hkG]
      exact Nat.div_div_self hnG hg0
    have hcard := card_words_eq_sum_primitive beta hbeta
    rw [hgcdBeta] at hcard
    have hnat :
        (∑ i ∈ n.divisors,
          Fintype.card (PrimitiveWordsOfContent (fun j => degree j / (g / i)))) =
          Fintype.card (WordsOfContent beta) := by
      calc
        (∑ i ∈ n.divisors,
            Fintype.card (PrimitiveWordsOfContent (fun j => degree j / (g / i)))) =
            ∑ e ∈ n.divisors,
              Fintype.card (PrimitiveWordsOfContent
                (fun j => degree j / (g / (n / e)))) := by
          symm
          exact Nat.sum_div_divisors n fun i =>
            Fintype.card (PrimitiveWordsOfContent (fun j => degree j / (g / i)))
        _ = ∑ e ∈ n.divisors,
              Fintype.card (PrimitiveWordsOfContent (fun j => beta j / e)) := by
          apply Finset.sum_congr rfl
          intro e he
          have heN : e ∣ n := Nat.dvd_of_mem_divisors he
          have hden : g / (n / e) = k * e := by
            calc
              g / (n / e) = (k * n) / (n / e) := by
                congr 1
                exact (Nat.div_mul_cancel hnG).symm
              _ = k * (n / (n / e)) := Nat.mul_div_assoc k (Nat.div_dvd_of_dvd heN)
              _ = k * e := by rw [Nat.div_div_self heN hn.ne']
          have hfun : (fun j => degree j / (g / (n / e))) =
              (fun j => beta j / e) := by
            funext j
            dsimp [beta]
            rw [hden, Nat.div_div_eq_div_mul]
          rw [hfun]
        _ = Fintype.card (WordsOfContent beta) := hcard.symm
    change (∑ i ∈ n.divisors,
      (Fintype.card (PrimitiveWordsOfContent (fun j => degree j / (g / i))) : ℤ)) =
        (Fintype.card (WordsOfContent beta) : ℤ)
    exact_mod_cast hnat
  have hinversion :=
    (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on
      {n : ℕ | n ∣ g} (fun _ _ hmn hnG => hmn.trans hnG)).mp hpremise g hgpos
      (dvd_refl g)
  calc
    (Fintype.card (PrimitiveWordsOfContent degree) : ℤ) = A g := by
      simp [A, Nat.div_self hgpos]
    _ = ∑ x ∈ g.divisorsAntidiagonal,
        (ArithmeticFunction.moebius x.1 : ℤ) * C x.2 := hinversion.symm
    _ = ∑ d ∈ g.divisors,
        ArithmeticFunction.moebius d * C (g / d) := by
      exact Nat.sum_divisorsAntidiagonal fun d e =>
        ArithmeticFunction.moebius d * C e
    _ = ∑ d ∈ g.divisors,
        ArithmeticFunction.moebius d *
          (Nat.multinomial Finset.univ (fun i => degree i / d) : ℤ) := by
      apply Finset.sum_congr rfl
      intro d hd
      have hdG : d ∣ g := Nat.dvd_of_mem_divisors hd
      congr 1
      dsimp [C]
      rw [Nat.div_div_self hdG hg0]
      exact_mod_cast card_wordsOfContent_eq_multinomial (degree := fun i => degree i / d)

/-- The number of Lyndon words with prescribed positive content is Witt's multigraded value. -/
theorem card_lyndonWordsOfContent_eq_wittMultigradedValue {r : ℕ}
    (degree : Fin r → ℕ) (hdegree : 0 < ∑ i, degree i) :
    (Fintype.card (LyndonWordsOfContent degree) : ℚ) = wittMultigradedValue degree := by
  let n := ∑ i, degree i
  have hn : 0 < n := hdegree
  have hmobZ := card_primitiveWords_eq_moebius_sum degree hdegree
  have hmobQ :
      (Fintype.card (PrimitiveWordsOfContent degree) : ℚ) =
        ∑ d ∈ Nat.divisors (Finset.univ.gcd degree),
          ((ArithmeticFunction.moebius d : ℤ) : ℚ) *
            (Nat.multinomial Finset.univ (fun i => degree i / d) : ℚ) := by
    exact_mod_cast hmobZ
  have horbit :
      (Fintype.card (PrimitiveWordsOfContent degree) : ℚ) =
        (n : ℚ) * Fintype.card (LyndonWordsOfContent degree) := by
    exact_mod_cast card_primitiveWords_eq_mul_lyndonWords degree
  rw [wittMultigradedValue]
  change (Fintype.card (LyndonWordsOfContent degree) : ℚ) =
    if n = 0 then 0 else (1 / (n : ℚ)) * _
  rw [ite_eq_right hn.ne']
  rw [← hmobQ, horbit]
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [one_div, ← mul_assoc, inv_mul_cancel₀ hnq, one_mul]

end MetaMathlibExt
