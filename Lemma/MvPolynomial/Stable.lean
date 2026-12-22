module
public import Initialize.Tactic.Attr.Basic
public import Def.Algebra.MvPolynomial.Stable
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option maxHeartbeats 800000
open scoped BigOperators ComplexOrder
open Filter Function MvPolynomial MathlibExt.Algebra.MvPolynomialStable
open Complex (I)


/--
[derivative_univariateSpecialization](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Algebra/MvPolynomial/Stable.lean)
-/
@[path]
private lemma main
  [CommRing S] [DecidableEq σ]
  {i : σ}
  {x : σ → S}
  {p : MvPolynomial σ S} :
-- imply
  univariateSpecialization i x (pderiv i p) =
    Polynomial.derivative (univariateSpecialization i x p) := by
-- proof
  induction p using MvPolynomial.induction_on with
  | C a => simp [univariateSpecialization]
  | add p q h_p h_q =>
    simp only [univariateSpecialization] at h_p h_q ⊢
    simp only [map_add]
    rw [h_p, h_q]
  | mul_X p j h_p =>
    simp only [univariateSpecialization] at h_p ⊢
    if hji : j = i then
      subst j
      simp only [pderiv_mul, pderiv_X_self, mul_one, map_add, map_mul, eval₂Hom_X',
        Polynomial.derivative_mul]
      rw [h_p]
      simp
    else
      simp only [pderiv_mul, pderiv_X_of_ne hji, mul_zero, add_zero, map_mul,
        eval₂Hom_X', Polynomial.derivative_mul]
      simp only [hji, ↓reduceIte, Polynomial.derivative_C, mul_zero, add_zero]
      rw [h_p]

/--
[eval_univariateSpecialization](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Algebra/MvPolynomial/Stable.lean)
-/
@[path]
private lemma eval_univariateSpecialization_path
  [CommRing S] [DecidableEq σ]
  {i : σ}
  {x : σ → S}
  {t : S}
  {p : MvPolynomial σ S} :
-- imply
  Polynomial.eval t (univariateSpecialization i x p) =
    MvPolynomial.eval (update x i t) p := by
-- proof
  change (Polynomial.evalRingHom t)
    ((eval₂Hom Polynomial.C (fun j ↦ if j = i then Polynomial.X else Polynomial.C (x j))) p) = _
  change ((Polynomial.evalRingHom t).comp
    (eval₂Hom Polynomial.C (fun j ↦ if j = i then Polynomial.X else Polynomial.C (x j)))) p = _
  have hcomp : (Polynomial.evalRingHom t).comp
    (eval₂Hom Polynomial.C (fun j ↦ if j = i then Polynomial.X else Polynomial.C (x j))) =
    MvPolynomial.eval (update x i t) := by
    apply MvPolynomial.ringHom_ext
    ·
      intro a
      simp
    ·
      intro j
      if hji : j = i then
        subst j
        simp
      else
        simp [hji, Function.update_of_ne]
  rw [hcomp]

/--
[map_star_univariateSpecialization](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Algebra/MvPolynomial/Stable.lean)
-/
@[path]
private lemma map_star_univariateSpecialization_path
  [DecidableEq σ]
  {i : σ}
  {a : σ → ℂ}
  {p : MvPolynomial σ ℂ}
-- given
  (h_p : MvPolynomial.map (starRingEnd ℂ) p = p)
  (h_a : ∀ j, j ≠ i → (starRingEnd ℂ) (a j) = a j) :
-- imply
  Polynomial.map (starRingEnd ℂ) (univariateSpecialization i a p) =
    univariateSpecialization i a p := by
-- proof
  let g : σ → Polynomial ℂ :=
    fun j ↦ if j = i then Polynomial.X else Polynomial.C (a j)
  have hg (j : σ) : Polynomial.map (starRingEnd ℂ) (g j) = g j := by
    if hji : j = i then
      simp [g, hji]
    else
      simp [g, hji, h_a j hji]
  change (Polynomial.mapRingHom (starRingEnd ℂ)) (eval₂Hom Polynomial.C g p) =
    eval₂Hom Polynomial.C g p
  rw [MvPolynomial.map_eval₂Hom]
  have hcomp : (Polynomial.mapRingHom (starRingEnd ℂ)).comp Polynomial.C =
    Polynomial.C.comp (starRingEnd ℂ) := by
    ext z
    simp
  rw [hcomp]
  have hg' : (fun j ↦ (Polynomial.mapRingHom (starRingEnd ℂ)) (g j)) = g := by
    funext j
    exact hg j
  rw [hg']
  rw [← MvPolynomial.eval₂Hom_map_hom, h_p]

/--
[ksRoots_im_nonpos_of_monic_limit](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Algebra/MvPolynomial/Stable.lean)
-/
@[path]
private lemma ksRoots_im_nonpos_of_monic_limit_path
  {p : Polynomial ℂ} {P : ℕ → Polynomial ℂ}
-- given
  (h_p : p.Monic) (h_P : ∀ n, (P n).Monic)
  (h_degree : ∀ n, (P n).natDegree = p.natDegree)
  (h_coeff : ∀ k, Filter.Tendsto (fun n ↦ (P n).coeff k) Filter.atTop
    (nhds (p.coeff k)))
  (h_upper : ∀ n z, z ∈ (P n).roots → z.im ≤ 0) :
-- imply
  ∀ z, z ∈ p.roots → z.im ≤ 0 := by
-- proof
  intro z h_z
  let d := p.natDegree
  let c : ℕ → Fin d → ℂ := fun n k ↦ (P n).coeff k
  have hc_tendsto : Filter.Tendsto c Filter.atTop
    (nhds (fun k : Fin d ↦ p.coeff k)) := by
    rw [tendsto_pi_nhds]
    intro k
    exact h_coeff k
  obtain ⟨C, hCpos, hC⟩ :=
    (Metric.isBounded_range_of_tendsto c hc_tendsto).exists_pos_norm_le
  have hcauchy (n : ℕ) : (Polynomial.cauchyBound (P n) : ℝ) ≤ C + 1 := by
    rw [Polynomial.cauchyBound]
    simp only [(h_P n).leadingCoeff, nnnorm_one, div_one, NNReal.coe_add, NNReal.coe_one]
    have h_sup : (↑(Finset.sup (Finset.range (P n).natDegree)
      (fun k ↦ nnnorm ((P n).coeff k))) : ℝ) ≤ C := by
      let Cnn : NNReal := ⟨C, le_of_lt hCpos⟩
      have h_sup_nn : Finset.sup (Finset.range (P n).natDegree)
        (fun k ↦ nnnorm ((P n).coeff k)) ≤ Cnn := by
        apply Finset.sup_le
        intro k hk
        rw [Finset.mem_range] at hk
        let j : Fin d := ⟨k, by simpa [d, h_degree n] using hk⟩
        have hj : ‖(P n).coeff k‖ ≤ C := calc
          _ = ‖c n j‖ := rfl
          _ ≤ ‖c n‖ := norm_le_pi_norm _ _
          _ ≤ C := hC (c n) ⟨n, rfl⟩
        exact_mod_cast hj
      exact_mod_cast h_sup_nn
    linarith
  have hbound (n : ℕ) (w : ℂ) (h_w : w ∈ (P n).roots) : ‖w‖ ≤ C + 1 :=
    (by exact_mod_cast ((Polynomial.isRoot_of_mem_roots h_w).norm_lt_cauchyBound (h_P n).ne_zero) : ‖w‖ < (Polynomial.cauchyBound (P n) : ℝ)).le.trans (hcauchy n)
  let L (n : ℕ) : List ℂ := (P n).roots.toList
  have hL (n : ℕ) : (L n).length = d := by
    dsimp [L, d]
    rw [Multiset.length_toList, ← (IsAlgClosed.splits (P n)).natDegree_eq_card_roots,
      h_degree n]
  let r : ℕ → Fin d → ℂ := fun n j ↦ (L n).get (Fin.cast (hL n).symm j)
  have hr_mem (n : ℕ) (j : Fin d) : r n j ∈ (P n).roots := by
    rw [← Multiset.mem_toList]
    exact List.get_mem _ _
  have hr_bound (n : ℕ) : ‖r n‖ ≤ C + 1 := by
    rw [pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ C + 1)]
    intro j
    exact hbound n (r n j) (hr_mem n j)
  have hr_ball (n : ℕ) : r n ∈ Metric.closedBall 0 (C + 1) := by
    exact mem_closedBall_zero_iff.mpr (hr_bound n)
  obtain ⟨rlim, hrlim, φ, hφ, hr_tendsto⟩ :=
    (isCompact_closedBall (0 : Fin d → ℂ) (C + 1)).tendsto_subseq hr_ball
  have hofFn (n : ℕ) : List.ofFn (r n) = L n := by
    apply List.ext_get
    · simp [hL n]
    ·
      intro k hk₁ hk₂
      simp only [List.get_ofFn]
      dsimp [r]
  have heval_prod (n : ℕ) :
    (P n).eval z = ∏ j : Fin d, (z - r n j) := by
    rw [(IsAlgClosed.splits (P n)).eval_eq_prod_roots_of_monic (h_P n)]
    rw [← Multiset.coe_toList (P n).roots, Multiset.map_coe, Multiset.prod_coe]
    change (List.map (fun x ↦ z - x) (L n)).prod = _
    rw [← hofFn n, List.map_ofFn, List.prod_ofFn]
    rfl
  have heval_tendsto : Filter.Tendsto (fun n ↦ (P (φ n)).eval z) Filter.atTop
    (nhds (p.eval z)) := by
    have hevalP (n : ℕ) : (P (φ n)).eval z =
      Finset.sum (Finset.range (d + 1)) fun k ↦ (P (φ n)).coeff k * z ^ k := by
      apply Polynomial.eval_eq_sum_range'
      dsimp [d]
      rw [h_degree]
      omega
    have hevalp : p.eval z =
        Finset.sum (Finset.range (d + 1)) fun k ↦ p.coeff k * z ^ k := by
      apply Polynomial.eval_eq_sum_range'
      dsimp [d]
      omega
    simp_rw [hevalP]
    rw [hevalp]
    apply tendsto_finsetSum
    intro k hk
    exact ((h_coeff k).comp hφ.tendsto_atTop).mul tendsto_const_nhds
  have h_prod_tendsto : Filter.Tendsto
    (fun n ↦ ∏ j : Fin d, (z - r (φ n) j)) Filter.atTop
    (nhds (∏ j : Fin d, (z - rlim j))) := by
    apply tendsto_finsetProd
    intro j hj
    exact tendsto_const_nhds.sub ((tendsto_pi_nhds.mp hr_tendsto) j)
  have heval_tendsto' : Filter.Tendsto
    (fun n ↦ ∏ j : Fin d, (z - r (φ n) j)) Filter.atTop (nhds (p.eval z)) := by
    convert heval_tendsto using 1
    ext n
    exact (heval_prod (φ n)).symm
  have h_p_eval : p.eval z = ∏ j : Fin d, (z - rlim j) :=
    tendsto_nhds_unique heval_tendsto' h_prod_tendsto
  have h_z0 : p.eval z = 0 := (Polynomial.mem_roots h_p.ne_zero).mp h_z
  rw [h_z0] at h_p_eval
  symm at h_p_eval
  simp only [Finset.prod_eq_zero_iff, Finset.mem_univ, true_and] at h_p_eval
  obtain ⟨j, hj⟩ := h_p_eval
  have hr_im : (rlim j).im ≤ 0 := by
    apply isClosed_Iic.mem_of_tendsto
      ((Complex.continuous_im.tendsto _).comp ((tendsto_pi_nhds.mp hr_tendsto) j))
    exact Filter.Eventually.of_forall fun n ↦
      h_upper (φ n) (r (φ n) j) (hr_mem (φ n) j)
  rwa [← sub_eq_zero.mp hj] at hr_im

/--
[ksTendsto_coeff_univariateSpecialization](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Algebra/MvPolynomial/Stable.lean)
-/
@[path]
private lemma ksTendsto_coeff_univariateSpecialization_path
  [DecidableEq σ]
  {z : α → σ → ℂ} {a : σ → ℂ} {l : Filter α}
-- given
  (i : σ) (p : MvPolynomial σ ℂ)
  (h_z : ∀ j, Filter.Tendsto (fun n ↦ z n j) l (nhds (a j))) (k : ℕ) :
-- imply
  Filter.Tendsto
    (fun n ↦ (univariateSpecialization i (z n) p).coeff k) l
    (nhds ((univariateSpecialization i a p).coeff k)) := by
-- proof
  revert k
  induction p using MvPolynomial.induction_on with
  | C c =>
    intro k
    simpa [univariateSpecialization] using (tendsto_const_nhds :
      Filter.Tendsto (fun _ : α ↦ (Polynomial.C c).coeff k) l
        (nhds ((Polynomial.C c).coeff k)))
  | add p q h_p h_q =>
    intro k
    simpa only [univariateSpecialization, map_add, Polynomial.coeff_add] using
      ((h_p k).add (h_q k))
  | mul_X p j h_p =>
    intro k
    if hji : j = i then
      subst j
      cases k with
      | zero =>
        simpa [univariateSpecialization] using (tendsto_const_nhds :
          Filter.Tendsto (fun _ : α ↦ (0 : ℂ)) l (nhds 0))
      | succ k =>
        simpa [univariateSpecialization, Polynomial.coeff_mul_X] using h_p k
    else
      simpa [univariateSpecialization, hji, Polynomial.coeff_mul_C] using
        ((h_p k).mul (h_z j))

/--
[ksUnivariateSpecialization_eq_map_polynomialIn](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Algebra/MvPolynomial/Stable.lean)
-/
@[path]
private lemma ksUnivariateSpecialization_eq_map_polynomialIn_path
  [CommRing S] [DecidableEq σ]
-- given
  (i : σ) (a : σ → S) (p : MvPolynomial σ S) :
-- imply
  univariateSpecialization i a p =
    Polynomial.map (eval (fun j : {j : σ // j ≠ i} ↦ a j)) (ksPolynomialIn i p) := by
-- proof
  unfold univariateSpecialization ksPolynomialIn
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q h_p h_q =>
    simpa only [map_add, Polynomial.map_add] using congrArg₂ (fun x y ↦ x + y) h_p h_q
  | mul_X p j h_p =>
    if hji : j = i then
      subst j
      simp only [map_mul]
      rw [h_p]
      simp
    else
      simp only [map_mul]
      rw [h_p]
      simp [hji]

/--
[ksTendsto_taylorCoeff_of_degree_le](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Algebra/MvPolynomial/Stable.lean)
-/
@[path]
private lemma ksTendsto_taylorCoeff_of_degree_le_path
  {p : Polynomial ℂ} {P : ℕ → Polynomial ℂ} {D : ℕ}
-- given
  (a : ℂ)
  (h_degree : ∀ n, (P n).natDegree ≤ D)
  (h_coeff : ∀ k, Tendsto (fun n ↦ (P n).coeff k) atTop (nhds (p.coeff k)))
  (k : ℕ) :
-- imply
  Tendsto (fun n ↦ ((P n).taylor a).coeff k) atTop
    (nhds ((p.taylor a).coeff k)) := by
-- proof
  simp only [Polynomial.taylor_coeff]
  have heval (q : Polynomial ℂ) (h_q : q.natDegree ≤ D) :
    (Polynomial.hasseDeriv k q).eval a =
      Finset.sum (Finset.range (D + 1))
        fun j ↦ ((j + k).choose k : ℂ) * q.coeff (j + k) * a ^ j := by
    have hdeg : (Polynomial.hasseDeriv k q).natDegree < D + 1 := by
      refine (Polynomial.natDegree_hasseDeriv_le q k).trans_lt ?_
      exact lt_of_le_of_lt ((Nat.sub_le q.natDegree k).trans h_q) (Nat.lt_succ_self D)
    rw [Polynomial.eval_eq_sum_range' hdeg a]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Polynomial.hasseDeriv_coeff]
  have h_pdegree : p.natDegree ≤ D := by
    if h_p : p = 0 then
      simp [h_p]
    else
      by_contra h
      have hk : D < p.natDegree := Nat.lt_of_not_ge h
      have ht := h_coeff p.natDegree
      have h_zero : ∀ᶠ n in atTop, (P n).coeff p.natDegree = 0 :=
        Filter.Eventually.of_forall fun n ↦
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (h_degree n) hk)
      have hlimzero : Tendsto (fun n ↦ (P n).coeff p.natDegree) atTop (nhds 0) :=
        tendsto_const_nhds.congr' (Filter.EventuallyEq.symm h_zero)
      exact (by simpa [Polynomial.coeff_natDegree] using Polynomial.leadingCoeff_ne_zero.mpr h_p : p.coeff p.natDegree ≠ 0) (tendsto_nhds_unique ht hlimzero)
  rw [heval p h_pdegree]
  simp_rw [heval (P _) (h_degree _)]
  apply tendsto_finsetSum
  intro j hj
  exact ((tendsto_const_nhds.mul (h_coeff (j + k))).mul tendsto_const_nhds)

/--
[ksEventually_exists_root_norm_sub_lt](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Algebra/MvPolynomial/Stable.lean)
-/
@[path]
private lemma ksEventually_exists_root_norm_sub_lt_path
  {a : ℂ} {e : ℝ}
  {p : Polynomial ℂ} {P : ℕ → Polynomial ℂ} {D : ℕ}
-- given
  (h_p : p ≠ 0) (h_degree : ∀ n, (P n).natDegree ≤ D)
  (h_coeff : ∀ k, Tendsto (fun n ↦ (P n).coeff k) atTop (nhds (p.coeff k)))
  (h_a : p.eval a = 0) (h_e : e > 0) :
-- imply
  ∀ᶠ n in atTop, ∃ z ∈ (P n).roots, ‖z - a‖ < e := by
-- proof
  let q := p.taylor a
  let Q (n : ℕ) : Polynomial ℂ := (P n).taylor a
  have h_q : q ≠ 0 := (p.taylor_eq_zero a).not.mpr h_p
  let k := q.natTrailingDegree
  have h_qk : q.coeff k ≠ 0 := Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr h_q
  have hQcoeff (j : ℕ) : Tendsto (fun n ↦ (Q n).coeff j) atTop
    (nhds (q.coeff j)) :=
    ksTendsto_taylorCoeff_of_degree_le_path (p := p) (P := P) (D := D) (a := a)
      (h_degree := h_degree) (h_coeff := h_coeff) (k := j)
  have hQdegree (n : ℕ) : (Q n).natDegree ≤ D := by
    simp only [Q, Polynomial.natDegree_taylor]
    exact h_degree n
  have hQk_ne : ∀ᶠ n in atTop, (Q n).coeff k ≠ 0 :=
    (hQcoeff k).eventually_ne h_qk
  have hQ_ne : ∀ᶠ n in atTop, Q n ≠ 0 := hQk_ne.mono fun n hn h_zero ↦ by
    rw [h_zero, Polynomial.coeff_zero] at hn
    exact hn rfl
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  push Not at hnot
  have hfreq : ∃ᶠ n in atTop,
    (∀ z ∈ (P n).roots, e ≤ ‖z - a‖) ∧ Q n ≠ 0 := hnot.and_eventually hQ_ne
  obtain ⟨ns, hns, hbad⟩ := exists_seq_forall_of_frequently hfreq
  have hQsub_ne (n : ℕ) : Q (ns n) ≠ 0 := (hbad n).2
  have hQzero_ne (n : ℕ) : (Q (ns n)).coeff 0 ≠ 0 := by
    simp only [Q, Polynomial.taylor_coeff_zero]
    intro h_z
    have hPne : P (ns n) ≠ 0 := by
      intro h_zero
      apply hQsub_ne n
      simp [Q, h_zero]
    simpa using (not_lt_of_ge ((hbad n).1 a ((Polynomial.mem_roots hPne).mpr h_z)))
      (by simpa using h_e)
  let R (n : ℕ) : Polynomial ℂ :=
    (Q (ns n)).reverse * Polynomial.C (Q (ns n)).reverse.leadingCoeff⁻¹
  have hRmonic (n : ℕ) : (R n).Monic :=
    Polynomial.monic_mul_leadingCoeff_inv
      (Polynomial.reverse_eq_zero.not.mpr (hQsub_ne n))
  have hRdegree (n : ℕ) : (R n).natDegree ≤ D := calc
    _ ≤ (Q (ns n)).reverse.natDegree + (Polynomial.C (Q (ns n)).reverse.leadingCoeff⁻¹).natDegree :=
      Polynomial.natDegree_mul_le
    _ ≤ D + 0 := Nat.add_le_add
      ((Q (ns n)).reverse_natDegree_le.trans (hQdegree (ns n))) (by simp)
    _ = D := by simp
  have hRroots (n : ℕ) (z : ℂ) (h_z : z ∈ (R n).roots) : ‖z‖ ≤ e⁻¹ := by
    have hlc0 : (Q (ns n)).reverse.leadingCoeff ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr
        (Polynomial.reverse_eq_zero.not.mpr (hQsub_ne n))
    have hlc : (Q (ns n)).reverse.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero hlc0
    have h_zrev : z ∈ (Q (ns n)).reverse.roots := by
      simp only [R] at h_z
      rwa [mul_comm, Polynomial.roots_C_mul _ hlc] at h_z
    have h_z0 : z ≠ 0 := by
      intro h_z0
      subst z
      have h_zero : (Q (ns n)).reverse.eval 0 = 0 :=
        (Polynomial.mem_roots
          (Polynomial.reverse_eq_zero.not.mpr (hQsub_ne n))).mp h_zrev
      have h_coeff : (Q (ns n)).reverse.coeff 0 = 0 := by
        simpa [Polynomial.coeff_zero_eq_eval_zero] using h_zero
      rw [Polynomial.coeff_zero_reverse] at h_coeff
      exact Polynomial.leadingCoeff_ne_zero.mpr (hQsub_ne n) h_coeff
    have h_zinvQ : (Q (ns n)).eval z⁻¹ = 0 := by
      have hrevzero : (Q (ns n)).reverse.eval z = 0 :=
        (Polynomial.mem_roots
          (Polynomial.reverse_eq_zero.not.mpr (hQsub_ne n))).mp h_zrev
      let hinv : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero h_z0)
      apply (Polynomial.eval₂_reverse_eq_zero_iff (RingHom.id ℂ) z⁻¹ (Q (ns n))).mp
      rw [Polynomial.eval₂_eq_eval_map]
      simpa only [Polynomial.map_id, invOf_eq_inv, inv_inv] using hrevzero
    have h_zinvP : (P (ns n)).eval (z⁻¹ + a) = 0 := by
      simpa [Q, Polynomial.taylor_eval] using h_zinvQ
    have hPne : P (ns n) ≠ 0 := by
      intro h_zero
      apply hQsub_ne n
      simp [Q, h_zero]
    have hroot : z⁻¹ + a ∈ (P (ns n)).roots :=
      (Polynomial.mem_roots hPne).mpr h_zinvP
    simpa [add_sub_cancel_right] using
      (le_inv_comm₀ h_e (norm_pos_iff.mpr h_z0)).mp
        (by simpa [add_sub_cancel_right] using (hbad n).1 (z⁻¹ + a) hroot)
  let C : ℝ := max e⁻¹ 1 ^ D * (D.choose (D / 2) : ℝ)
  have hRcoeff (n j : ℕ) : ‖(R n).coeff j‖ ≤ C := by
    simpa [C] using Polynomial.coeff_bdd_of_roots_le (RingHom.id ℂ)
      (hRmonic n) (by simpa using IsAlgClosed.splits (R n)) (hRdegree n)
      (by simpa using hRroots n) j
  have hbound (n : ℕ) : ‖(Q (ns n)).coeff k‖ ≤
    ‖(Q (ns n)).coeff 0‖ * C := by
    if hkdeg : k ≤ (Q (ns n)).natDegree then
      let j := (Q (ns n)).natDegree - k
      have hrevcoeff : (Q (ns n)).reverse.coeff j = (Q (ns n)).coeff k := by
        rw [Polynomial.coeff_reverse, Polynomial.revAt_le]
        · simp [j, Nat.sub_sub_self hkdeg]
        · exact Nat.sub_le _ _
      have hlc : (Q (ns n)).reverse.leadingCoeff = (Q (ns n)).coeff 0 := by
        rw [Polynomial.reverse_leadingCoeff, Polynomial.trailingCoeff,
          (Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr (hQzero_ne n)))]
      have h_coeffR : (R n).coeff j =
        (Q (ns n)).coeff k * ((Q (ns n)).coeff 0)⁻¹ := by
        simp only [R, Polynomial.coeff_mul_C, hlc, hrevcoeff]
      have heq : ‖(Q (ns n)).coeff k‖ =
        ‖(Q (ns n)).coeff 0‖ * ‖(R n).coeff j‖ := by
        rw [h_coeffR, norm_mul, norm_inv]
        calc
          _ = ‖(Q (ns n)).coeff k‖ * ‖(Q (ns n)).coeff 0‖ / ‖(Q (ns n)).coeff 0‖ :=
            (mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr (hQzero_ne n))).symm
          _ = ‖(Q (ns n)).coeff 0‖ * (‖(Q (ns n)).coeff k‖ * ‖(Q (ns n)).coeff 0‖⁻¹) := by
            rw [div_eq_mul_inv]
            ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left (hRcoeff n j) (norm_nonneg _)
    else
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hkdeg),
        norm_zero]
      positivity
  have hleft : Tendsto (fun n ↦ ‖(Q (ns n)).coeff k‖) atTop
    (nhds ‖q.coeff k‖) := ((hQcoeff k).comp hns).norm
  have hright : Tendsto (fun n ↦ ‖(Q (ns n)).coeff 0‖ * C) atTop (nhds 0) := by
    have h_qzero : q.coeff 0 = 0 := by
      simpa [q, Polynomial.taylor_coeff_zero] using h_a
    simpa [h_qzero] using (((hQcoeff 0).comp hns).norm.mul_const C)
  exact h_qk (norm_eq_zero.mp ((le_of_tendsto_of_tendsto hleft hright
    (Filter.Eventually.of_forall hbound)).antisymm (norm_nonneg _)))

/--
[roots_im_nonpos_univariateSpecialization](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Algebra/MvPolynomial/Stable.lean)
leaves every root of a nonzero specialization in the closed lower half-plane.
-/
@[path]
private lemma roots_im_nonpos_univariateSpecialization_path
  [DecidableEq σ]
  {i : σ} {p : MvPolynomial σ ℂ} {a : σ → ℂ}
-- given
  (h_p : p.IsStable) (h_a : ∀ j, j ≠ i → (a j).im ≥ 0)
  (h_q : univariateSpecialization i a p ≠ 0) :
-- imply
  ∀ w ∈ (univariateSpecialization i a p).roots, w.im ≤ 0 := by
-- proof
  let δ (n : ℕ) : ℂ := 1 / ((n : ℂ) + 1)
  let z : ℕ → σ → ℂ := fun n j ↦ if j = i then a j else a j + δ n * I
  have hδ : Tendsto δ atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h_z (j : σ) : Tendsto (fun n ↦ z n j) atTop (nhds (a j)) := by
    if hji : j = i then
      simp [z, hji]
    else
      simpa [z, hji] using tendsto_const_nhds.add (hδ.mul_const I)
  let q := univariateSpecialization i a p
  let P (n : ℕ) : Polynomial ℂ := univariateSpecialization i (z n) p
  have h_degree (n : ℕ) : (P n).natDegree ≤ p.degreeOf i := by
    rw [show P n = univariateSpecialization i (z n) p by rfl,
      ksUnivariateSpecialization_eq_map_polynomialIn_path]
    exact Polynomial.natDegree_map_le.trans_eq (degreeOf_eq_natDegree i p).symm
  have h_coeff (k : ℕ) : Tendsto (fun n ↦ (P n).coeff k) atTop
    (nhds (q.coeff k)) :=
    ksTendsto_coeff_univariateSpecialization_path (z := z) (a := a) (l := atTop)
      (i := i) (p := p) (h_z := h_z) (k := k)
  have h_upper (n : ℕ) (w : ℂ) (h_w : w ∈ (P n).roots) : w.im ≤ 0 := by
    by_contra hn
    have h_wpos : 0 < w.im := lt_of_not_ge hn
    have hall (j : σ) : 0 < (Function.update (z n) i w j).im := by
      if hji : j = i then
        subst j
        simpa using h_wpos
      else
        rw [Function.update_of_ne hji]
        have hδpos : 0 < (δ n).re := by
          dsimp [δ]
          rw [one_div, Complex.inv_re]
          norm_num [Complex.normSq]
          positivity
        simp only [z, hji, ↓reduceIte, Complex.add_im, Complex.mul_im, Complex.I_im,
          Complex.I_re, mul_one, mul_zero]
        linarith [h_a j hji]
    have hnonzero := h_p (Function.update (z n) i w) hall
    have hroot : (P n).eval w = 0 := by
      simpa [Polynomial.IsRoot] using Polynomial.isRoot_of_mem_roots h_w
    have heval : (P n).eval w = MvPolynomial.eval (Function.update (z n) i w) p :=
      eval_univariateSpecialization_path (i := i) (x := z n) (t := w) (p := p)
    rw [heval] at hroot
    exact hnonzero hroot
  intro w h_w
  by_contra hn
  have h_wpos : 0 < w.im := lt_of_not_ge hn
  let e := w.im / 2
  have he : 0 < e := by dsimp [e]; linarith
  have h_wzero : q.eval w = 0 := (Polynomial.mem_roots h_q).mp h_w
  obtain ⟨n, v, hvroot, hvclose⟩ :=
    (ksEventually_exists_root_norm_sub_lt_path (a := w) (e := w.im / 2)
      (p := q) (P := P) (D := p.degreeOf i)
      (h_p := h_q) (h_degree := h_degree) (h_coeff := h_coeff)
      (h_a := h_wzero) (h_e := he)).exists
  have hvupper : v.im ≤ 0 := h_upper n v hvroot
  have himdist : |v.im - w.im| ≤ ‖v - w‖ := by
    simpa only [Complex.sub_im] using Complex.abs_im_le_norm (v - w)
  have h_wle : w.im ≤ |v.im - w.im| := by
    rw [abs_of_nonpos (by linarith)]
    linarith
  linarith

/--
[ksRoots_im_nonpos_univariateSpecialization](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Algebra/MvPolynomial/Stable.lean)
-/
@[path]
private lemma ksRoots_im_nonpos_univariateSpecialization_path
  [DecidableEq σ]
  {i : σ} {p : MvPolynomial σ ℂ} {d : ℕ} {a : σ → ℂ}
-- given
  (h_p : p.IsStable)
  (h_monic : ∀ x, (univariateSpecialization i x p).Monic)
  (h_degree : ∀ x, (univariateSpecialization i x p).natDegree = d)
  (h_a : ∀ j, j ≠ i → (a j).im ≥ 0) :
-- imply
  ∀ w ∈ (univariateSpecialization i a p).roots, w.im ≤ 0 := by
-- proof
  let δ (n : ℕ) : ℂ := 1 / ((n : ℂ) + 1)
  let z : ℕ → σ → ℂ := fun n j ↦ if j = i then a j else a j + δ n * I
  have hδ : Filter.Tendsto δ Filter.atTop (nhds 0) := by
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have h_z (j : σ) : Filter.Tendsto (fun n ↦ z n j) Filter.atTop (nhds (a j)) := by
    if hji : j = i then
      simp [z, hji]
    else
      simpa [z, hji] using tendsto_const_nhds.add (hδ.mul_const I)
  let q := univariateSpecialization i a p
  let P (n : ℕ) : Polynomial ℂ := univariateSpecialization i (z n) p
  have h_qmonic : q.Monic := h_monic a
  have h_Pmonic (n : ℕ) : (P n).Monic := h_monic (z n)
  have h_Pdegree (n : ℕ) : (P n).natDegree = q.natDegree := by
    rw [h_degree (z n), h_degree a]
  have h_coeff (k : ℕ) : Filter.Tendsto (fun n ↦ (P n).coeff k) Filter.atTop
    (nhds (q.coeff k)) :=
    ksTendsto_coeff_univariateSpecialization_path (z := z) (a := a) (l := Filter.atTop)
      (i := i) (p := p) (h_z := h_z) (k := k)
  have h_upper (n : ℕ) (w : ℂ) (h_w : w ∈ (P n).roots) : w.im ≤ 0 := by
    by_contra hn
    have h_wpos : 0 < w.im := lt_of_not_ge hn
    have hall (j : σ) : 0 < (Function.update (z n) i w j).im := by
      if hji : j = i then
        subst j
        simpa using h_wpos
      else
        rw [Function.update_of_ne hji]
        have hδpos : 0 < (δ n).re := by
          dsimp [δ]
          rw [one_div, Complex.inv_re]
          norm_num [Complex.normSq]
          positivity
        simp only [z, hji, ↓reduceIte, Complex.add_im, Complex.mul_im, Complex.I_im,
          Complex.I_re, mul_one, mul_zero]
        linarith [h_a j hji]
    have hnonzero := h_p (Function.update (z n) i w) hall
    have hroot : (P n).eval w = 0 := by
      simpa [Polynomial.IsRoot] using Polynomial.isRoot_of_mem_roots h_w
    have heval : (P n).eval w = MvPolynomial.eval (Function.update (z n) i w) p :=
      eval_univariateSpecialization_path (i := i) (x := z n) (t := w) (p := p)
    rw [heval] at hroot
    exact hnonzero hroot
  exact ksRoots_im_nonpos_of_monic_limit_path (p := q) (P := P) (h_p := h_qmonic)
    (h_P := h_Pmonic) (h_degree := h_Pdegree) (h_coeff := h_coeff) (h_upper := h_upper)

/--
[isRealRooted_univariateSpecialization_of_isRealStable](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Algebra/MvPolynomial/Stable.lean)
values, provided the resulting univariate degree is constant.
-/
@[path]
private lemma isRealRooted_univariateSpecialization_of_isRealStable_path
  [DecidableEq σ]
  {i : σ} {p : MvPolynomial σ ℂ} {d : ℕ} {a : σ → ℂ}
-- given
  (h_p : p.IsRealStable) (h_monic : ∀ x, (univariateSpecialization i x p).Monic)
  (h_degree : ∀ x, (univariateSpecialization i x p).natDegree = d)
  (h_a : ∀ j, j ≠ i → (a j).im = 0) :
-- imply
  (univariateSpecialization i a p).IsRealRooted := by
-- proof
  let q := univariateSpecialization i a p
  have h_upper : ∀ z ∈ q.roots, z.im ≤ 0 :=
    ksRoots_im_nonpos_univariateSpecialization_path (i := i) (p := p) (d := d) (a := a)
      (h_p := h_p.2) (h_monic := h_monic) (h_degree := h_degree)
      (h_a := fun j hji ↦ (h_a j hji).ge)
  have hfixed (j : σ) (hji : j ≠ i) : (starRingEnd ℂ) (a j) = a j := by
    apply Complex.ext <;> simp [h_a j hji]
  exact Polynomial.isRealRooted_of_map_star_eq_self_of_roots_im_nonpos q (h_monic a).ne_zero
    (map_star_univariateSpecialization_path (i := i) (a := a) (p := p) h_p.1 hfixed) h_upper

/--
[ksInv_im_neg_of_im_pos](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Algebra/MvPolynomial/Stable.lean)
-/
@[path]
private lemma ksInv_im_neg_of_im_pos_path
  {z : ℂ}
-- given
  (h_z : z.im > 0) :
-- imply
  z⁻¹.im < 0 := by
-- proof
  rw [Complex.inv_im]
  apply div_neg_of_neg_of_pos
  · exact neg_neg_of_pos h_z
  ·
    rw [Complex.normSq_pos]
    intro h
    subst z
    norm_num at h_z

/--
[ksIm_sum_inv_sub_neg](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Algebra/MvPolynomial/Stable.lean)
-/
@[path]
private lemma ksIm_sum_inv_sub_neg_path
  {w : ℂ} {s : Multiset ℂ}
-- given
  (h_w : w.im > 0) (h_s : ∀ z ∈ s, z.im ≤ 0) (h_s0 : s ≠ 0) :
-- imply
  0 > Complex.im (Multiset.sum (s.map fun z ↦ 1 / (w - z))) := by
-- proof
  induction s using Multiset.induction_on with
  | empty => exact (h_s0 rfl).elim
  | cons a s ih =>
    have ha_im : 0 < (w - a).im := by
      rw [Complex.sub_im]
      linarith [h_s a (by simp), h_w]
    have ha : (1 / (w - a)).im < 0 := by
      simpa only [one_div] using ksInv_im_neg_of_im_pos_path (z := w - a) ha_im
    rw [Multiset.map_cons, Multiset.sum_cons, Complex.add_im]
    if htail : s = 0 then
      subst s
      simpa using ha
    else
      have htail_mem : ∀ z ∈ s, z.im ≤ 0 := fun z h_z =>
        h_s z (Multiset.mem_cons_of_mem h_z)
      have htail_im : 0 > Complex.im (Multiset.sum (s.map fun z ↦ 1 / (w - z))) :=
        ih htail_mem htail
      linarith

/--
[ksEval_sub_derivative_ne_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Algebra/MvPolynomial/Stable.lean)
-/
@[path]
private lemma ksEval_sub_derivative_ne_zero_path
  {p : Polynomial ℂ} {w : ℂ}
-- given
  (h_w : w.im > 0) (h_pw : p.eval w ≠ 0)
  (h_roots : ∀ z ∈ p.roots, z.im ≤ 0) :
-- imply
  (p - p.derivative).eval w ≠ 0 := by
-- proof
  intro h_zero
  have hder : p.derivative.eval w = p.eval w :=
    (sub_eq_zero.mp (by simpa [Polynomial.eval_sub] using h_zero)).symm
  have hlog := (IsAlgClosed.splits p).eval_derivative_div_eval_of_ne_zero h_pw
  have h_sum : Multiset.sum (p.roots.map fun z ↦ 1 / (w - z)) = 1 := by
    rw [← hlog, hder]
    exact div_self h_pw
  if h_roots0 : p.roots = 0 then
    rw [h_roots0] at h_sum
    simp at h_sum
  else
    have hneg := ksIm_sum_inv_sub_neg_path (w := w) (s := p.roots)
      (h_w := h_w) (h_s := h_roots) (h_s0 := h_roots0)
    have him := congrArg Complex.im h_sum
    rw [Complex.one_im] at him
    linarith

/--
[sub_pderiv](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Algebra/MvPolynomial/Stable.lean)
-/
@[path]
private lemma IsStable_sub_pderiv_path
  {p : MvPolynomial σ ℂ}
-- given
  (h_p : p.IsStable) (i : σ) :
-- imply
  (p - pderiv i p).IsStable := by
-- proof
  classical
  intro z h_z
  let q : Polynomial ℂ := univariateSpecialization i z p
  have h_qz : q.eval (z i) ≠ 0 := by
    have h_pz := h_p z h_z
    simpa [q, eval_univariateSpecialization_path] using h_pz
  have h_roots : ∀ a ∈ q.roots, a.im ≤ 0 := by
    intro a ha
    by_contra hnot
    have ha_pos : a.im > 0 := lt_of_not_ge hnot
    have h_upper : ∀ j, 0 < (Function.update z i a j).im := by
      intro j
      if hji : j = i then
        subst j
        simpa using ha_pos
      else
        simpa [Function.update_of_ne hji] using h_z j
    have hnonzero := h_p (Function.update z i a) h_upper
    have hroot : q.eval a = 0 := by
      simpa [Polynomial.IsRoot] using Polynomial.isRoot_of_mem_roots ha
    have heval : q.eval a = MvPolynomial.eval (Function.update z i a) p :=
      eval_univariateSpecialization_path (i := i) (x := z) (t := a) (p := p)
    rw [heval] at hroot
    exact hnonzero hroot
  have hne := ksEval_sub_derivative_ne_zero_path (p := q) (w := z i)
    (h_w := h_z i) (h_pw := h_qz) (h_roots := h_roots)
  have h_poly : univariateSpecialization i z (p - pderiv i p) = q - q.derivative := by
    have hsplit : univariateSpecialization i z (p - pderiv i p) =
        univariateSpecialization i z p - univariateSpecialization i z (pderiv i p) :=
      map_sub (eval₂Hom Polynomial.C
        (fun j ↦ if j = i then Polynomial.X else Polynomial.C (z j))) p (pderiv i p)
    rw [hsplit, main]
  have heval := eval_univariateSpecialization_path (i := i) (x := z) (t := z i)
    (p := p - pderiv i p)
  rw [h_poly] at heval
  intro h_zero
  apply hne
  rw [heval]
  simpa using h_zero

/--
[sub_pderiv](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Algebra/MvPolynomial/Stable.lean)
-/
@[path]
private lemma IsRealStable_sub_pderiv_path
  {p : MvPolynomial σ ℂ}
-- given
  (h_p : p.IsRealStable) (i : σ) :
-- imply
  (p - pderiv i p).IsRealStable := by
-- proof
  constructor
  · rw [map_sub, ← MvPolynomial.pderiv_map, h_p.1]
  · exact IsStable_sub_pderiv_path h_p.2 i

/--
[mixedDifferential](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Algebra/MvPolynomial/Stable.lean)
-/
@[path]
private lemma IsStable_mixedDifferential_path
  {p : MvPolynomial σ ℂ}
-- given
  (h_p : p.IsStable) (l_indices : List σ) :
-- imply
  (p.mixedDifferential l_indices).IsStable := by
-- proof
  revert p
  induction l_indices with
  | nil =>
    intro p h_p
    simpa using h_p
  | cons i is ih =>
    intro p h_p
    rw [MvPolynomial.mixedDifferential_cons]
    exact ih (IsStable_sub_pderiv_path h_p i)

/--
[mixedDifferential](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Algebra/MvPolynomial/Stable.lean)
-/
@[path]
private lemma IsRealStable_mixedDifferential_path
  {p : MvPolynomial σ ℂ}
-- given
  (h_p : p.IsRealStable) (l_indices : List σ) :
-- imply
  (p.mixedDifferential l_indices).IsRealStable := by
-- proof
  revert p
  induction l_indices with
  | nil =>
    intro p h_p
    simpa using h_p
  | cons i is ih =>
    intro p h_p
    rw [MvPolynomial.mixedDifferential_cons]
    exact ih (IsRealStable_sub_pderiv_path h_p i)

/--
[derivative_univariateSpecialization](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Algebra/MvPolynomial/Stable.lean)
-/
public abbrev MvPolynomial.derivative_univariateSpecialization
  {R : Type*} {σ : Type*} [CommRing R] [DecidableEq σ]
  {i : σ}
  {x : σ → R}
  {p : MvPolynomial σ R} :
-- imply
  univariateSpecialization i x (pderiv i p) =
    Polynomial.derivative (univariateSpecialization i x p) :=
-- proof
  main (S := R) (σ := σ) (i := i) (x := x) (p := p)

/--
[eval_univariateSpecialization](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Algebra/MvPolynomial/Stable.lean)
-/
public abbrev MvPolynomial.eval_univariateSpecialization
  {R : Type*} {σ : Type*} [CommRing R] [DecidableEq σ]
  {i : σ}
  {x : σ → R}
  {t : R}
  {p : MvPolynomial σ R} :
-- imply
  Polynomial.eval t (univariateSpecialization i x p) =
    MvPolynomial.eval (update x i t) p :=
-- proof
  eval_univariateSpecialization_path (S := R) (σ := σ) (i := i) (x := x) (t := t) (p := p)

/--
[map_star_univariateSpecialization](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Algebra/MvPolynomial/Stable.lean)
-/
public abbrev MvPolynomial.map_star_univariateSpecialization
  {σ : Type*} [DecidableEq σ]
  {i : σ}
  {a : σ → ℂ}
  {p : MvPolynomial σ ℂ}
-- given
  (h_p : MvPolynomial.map (starRingEnd ℂ) p = p)
  (h_a : ∀ j, j ≠ i → (starRingEnd ℂ) (a j) = a j) :
-- imply
  Polynomial.map (starRingEnd ℂ) (univariateSpecialization i a p) =
    univariateSpecialization i a p :=
-- proof
  map_star_univariateSpecialization_path (σ := σ) (i := i) (a := a) (p := p) (h_p := h_p) (h_a := h_a)

/--
[ksRoots_im_nonpos_of_monic_limit](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Algebra/MvPolynomial/Stable.lean)
-/
public abbrev MathlibExt.Algebra.MvPolynomialStable.ksRoots_im_nonpos_of_monic_limit
  (p : Polynomial ℂ) (P : ℕ → Polynomial ℂ)
  (h_p : p.Monic) (h_P : ∀ n, (P n).Monic)
  (h_degree : ∀ n, (P n).natDegree = p.natDegree)
  (h_coeff : ∀ k, Filter.Tendsto (fun n ↦ (P n).coeff k) Filter.atTop
    (nhds (p.coeff k)))
  (h_upper : ∀ n z, z ∈ (P n).roots → z.im ≤ 0) :
  ∀ z, z ∈ p.roots → z.im ≤ 0 :=
  ksRoots_im_nonpos_of_monic_limit_path (p := p) (P := P) (h_p := h_p) (h_P := h_P) (h_degree := h_degree) (h_coeff := h_coeff) (h_upper := h_upper)

/--
[ksTendsto_coeff_univariateSpecialization](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Algebra/MvPolynomial/Stable.lean)
-/
public abbrev MathlibExt.Algebra.MvPolynomialStable.ksTendsto_coeff_univariateSpecialization
  {σ α : Type*} [DecidableEq σ]
  (i : σ) (p : MvPolynomial σ ℂ) (z : α → σ → ℂ) (a : σ → ℂ)
  (l : Filter α) (h_z : ∀ j, Filter.Tendsto (fun n ↦ z n j) l (nhds (a j))) (k : ℕ) :
  Filter.Tendsto
    (fun n ↦ (univariateSpecialization i (z n) p).coeff k) l
    (nhds ((univariateSpecialization i a p).coeff k)) :=
  ksTendsto_coeff_univariateSpecialization_path (σ := σ) (α := α) (i := i) (p := p) (z := z) (a := a) (l := l) (h_z := h_z) (k := k)

/--
[ksUnivariateSpecialization_eq_map_polynomialIn](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Algebra/MvPolynomial/Stable.lean)
-/
public abbrev MathlibExt.Algebra.MvPolynomialStable.ksUnivariateSpecialization_eq_map_polynomialIn
  {σ R : Type*} [CommRing R] (i : σ) [DecidableEq σ]
  (a : σ → R) (p : MvPolynomial σ R) :
  univariateSpecialization i a p =
    Polynomial.map (eval (fun j : {j : σ // j ≠ i} ↦ a j)) (ksPolynomialIn i p) :=
  ksUnivariateSpecialization_eq_map_polynomialIn_path (σ := σ) (S := R) (i := i) (a := a) (p := p)

/--
[ksTendsto_taylorCoeff_of_degree_le](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Algebra/MvPolynomial/Stable.lean)
-/
public abbrev MathlibExt.Algebra.MvPolynomialStable.ksTendsto_taylorCoeff_of_degree_le
  (p : Polynomial ℂ) (P : ℕ → Polynomial ℂ) (D : ℕ) (a : ℂ)
  (h_degree : ∀ n, (P n).natDegree ≤ D)
  (h_coeff : ∀ k, Tendsto (fun n ↦ (P n).coeff k) atTop (nhds (p.coeff k)))
  (k : ℕ) :
  Tendsto (fun n ↦ ((P n).taylor a).coeff k) atTop
    (nhds ((p.taylor a).coeff k)) :=
  ksTendsto_taylorCoeff_of_degree_le_path (p := p) (P := P) (D := D) (a := a) (h_degree := h_degree) (h_coeff := h_coeff) (k := k)

/--
[ksEventually_exists_root_norm_sub_lt](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Algebra/MvPolynomial/Stable.lean)
-/
public abbrev MathlibExt.Algebra.MvPolynomialStable.ksEventually_exists_root_norm_sub_lt
  (p : Polynomial ℂ) (P : ℕ → Polynomial ℂ) (D : ℕ)
  (h_p : p ≠ 0) (h_degree : ∀ n, (P n).natDegree ≤ D)
  (h_coeff : ∀ k, Tendsto (fun n ↦ (P n).coeff k) atTop (nhds (p.coeff k)))
  {a : ℂ} (ha : p.eval a = 0) {e : ℝ} (h_e : e > 0) :
  ∀ᶠ n in atTop, ∃ z ∈ (P n).roots, ‖z - a‖ < e :=
  ksEventually_exists_root_norm_sub_lt_path (p := p) (P := P) (D := D) (h_p := h_p) (h_degree := h_degree) (h_coeff := h_coeff) (a := a) (h_a := ha) (e := e) (h_e := h_e)

/--
[roots_im_nonpos_univariateSpecialization](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Algebra/MvPolynomial/Stable.lean)
leaves every root of a nonzero specialization in the closed lower half-plane.
-/
public abbrev _root_.MvPolynomial.IsStable.roots_im_nonpos_univariateSpecialization
  {σ : Type*} [DecidableEq σ] {p : MvPolynomial σ ℂ} (h_p : p.IsStable)
  (i : σ) (a : σ → ℂ) (h_a : ∀ j, j ≠ i → (a j).im ≥ 0)
  (h_q : univariateSpecialization i a p ≠ 0) :
  ∀ w ∈ (univariateSpecialization i a p).roots, w.im ≤ 0 :=
  roots_im_nonpos_univariateSpecialization_path (σ := σ) (p := p) (h_p := h_p) (i := i) (a := a) (h_a := h_a) (h_q := h_q)

/--
[ksRoots_im_nonpos_univariateSpecialization](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Algebra/MvPolynomial/Stable.lean)
-/
public abbrev MathlibExt.Algebra.MvPolynomialStable.ksRoots_im_nonpos_univariateSpecialization
  {σ : Type*} [DecidableEq σ] (i : σ) (p : MvPolynomial σ ℂ)
  (h_p : p.IsStable) (d : ℕ)
  (h_monic : ∀ x, (univariateSpecialization i x p).Monic)
  (h_degree : ∀ x, (univariateSpecialization i x p).natDegree = d)
  (a : σ → ℂ) (h_a : ∀ j, j ≠ i → (a j).im ≥ 0) :
  ∀ w ∈ (univariateSpecialization i a p).roots, w.im ≤ 0 :=
  ksRoots_im_nonpos_univariateSpecialization_path (σ := σ) (i := i) (p := p) (h_p := h_p) (d := d) (h_monic := h_monic) (h_degree := h_degree) (a := a) (h_a := h_a)

/--
[isRealRooted_univariateSpecialization_of_isRealStable](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Algebra/MvPolynomial/Stable.lean)
values, provided the resulting univariate degree is constant.
-/
public abbrev _root_.MvPolynomial.isRealRooted_univariateSpecialization_of_isRealStable
  {σ : Type*} [DecidableEq σ] (i : σ) (p : MvPolynomial σ ℂ)
  (h_p : p.IsRealStable) (d : ℕ)
  (h_monic : ∀ x, (univariateSpecialization i x p).Monic)
  (h_degree : ∀ x, (univariateSpecialization i x p).natDegree = d)
  (a : σ → ℂ) (h_a : ∀ j, j ≠ i → (a j).im = 0) :
  (univariateSpecialization i a p).IsRealRooted :=
  isRealRooted_univariateSpecialization_of_isRealStable_path (σ := σ) (i := i) (p := p) (h_p := h_p) (d := d) (h_monic := h_monic) (h_degree := h_degree) (a := a) (h_a := h_a)

/--
[ksInv_im_neg_of_im_pos](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Algebra/MvPolynomial/Stable.lean)
-/
public abbrev MathlibExt.Algebra.MvPolynomialStable.ksInv_im_neg_of_im_pos
  (z : ℂ) (h_z : z.im > 0) : z⁻¹.im < 0 :=
  ksInv_im_neg_of_im_pos_path (z := z) (h_z := h_z)

/--
[ksIm_sum_inv_sub_neg](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Algebra/MvPolynomial/Stable.lean)
-/
public abbrev MathlibExt.Algebra.MvPolynomialStable.ksIm_sum_inv_sub_neg
  (w : ℂ) (h_w : w.im > 0) (s : Multiset ℂ)
  (h_s : ∀ z ∈ s, z.im ≤ 0) (h_s0 : s ≠ 0) :
  0 > Complex.im (Multiset.sum (s.map fun z ↦ 1 / (w - z))) :=
  ksIm_sum_inv_sub_neg_path (w := w) (h_w := h_w) (s := s) (h_s := h_s) (h_s0 := h_s0)

/--
[ksEval_sub_derivative_ne_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Algebra/MvPolynomial/Stable.lean)
-/
public abbrev MathlibExt.Algebra.MvPolynomialStable.ksEval_sub_derivative_ne_zero
  (p : Polynomial ℂ) (w : ℂ)
  (h_w : w.im > 0) (h_pw : p.eval w ≠ 0)
  (h_roots : ∀ z ∈ p.roots, z.im ≤ 0) :
  (p - p.derivative).eval w ≠ 0 :=
  ksEval_sub_derivative_ne_zero_path (p := p) (w := w) (h_w := h_w) (h_pw := h_pw) (h_roots := h_roots)

/--
[sub_pderiv](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Algebra/MvPolynomial/Stable.lean)
-/
public abbrev _root_.MvPolynomial.IsStable.sub_pderiv
  {σ : Type*}
  {p : MvPolynomial σ ℂ} (h_p : p.IsStable) (i : σ) :
  (p - pderiv i p).IsStable :=
  IsStable_sub_pderiv_path (σ := σ) (p := p) (h_p := h_p) (i := i)

/--
[sub_pderiv](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Algebra/MvPolynomial/Stable.lean)
-/
public abbrev _root_.MvPolynomial.IsRealStable.sub_pderiv
  {σ : Type*}
  {p : MvPolynomial σ ℂ} (h_p : p.IsRealStable) (i : σ) :
  (p - pderiv i p).IsRealStable :=
  IsRealStable_sub_pderiv_path (σ := σ) (p := p) (h_p := h_p) (i := i)

/--
[mixedDifferential](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Algebra/MvPolynomial/Stable.lean)
-/
public abbrev _root_.MvPolynomial.IsStable.mixedDifferential
  {σ : Type*}
  {p : MvPolynomial σ ℂ} (h_p : p.IsStable) (l_indices : List σ) :
  (p.mixedDifferential l_indices).IsStable :=
  IsStable_mixedDifferential_path (σ := σ) (p := p) (h_p := h_p) (l_indices := l_indices)

/--
[mixedDifferential](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Algebra/MvPolynomial/Stable.lean)
-/
public abbrev _root_.MvPolynomial.IsRealStable.mixedDifferential
  {σ : Type*}
  {p : MvPolynomial σ ℂ} (h_p : p.IsRealStable) (l_indices : List σ) :
  (p.mixedDifferential l_indices).IsRealStable :=
  IsRealStable_mixedDifferential_path (σ := σ) (p := p) (h_p := h_p) (l_indices := l_indices)

/--
[_root_.MvPolynomial.IsStable.roots_im_nonpos_univariateSpecialization](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Algebra/MvPolynomial/Stable.lean)
-/
public abbrev MathlibExt.Algebra.MvPolynomialStable.MvPolynomial_IsStable_roots_im_nonpos_univariateSpecialization_eq
  [DecidableEq σ]
  {p : MvPolynomial σ ℂ}
  {i : σ}
  {a : σ → ℂ}
-- given
  (h_p : p.IsStable)
  (h_a : ∀ j, j ≠ i → 0 ≤ (a j).im)
  (h_q : univariateSpecialization i a p ≠ 0) :
-- imply
  ∀ w ∈ (univariateSpecialization i a p).roots, w.im ≤ 0 := by
-- proof
  apply MvPolynomial.IsStable.roots_im_nonpos_univariateSpecialization h_p i a h_a h_q

/--
[_root_.MvPolynomial.isRealRooted_univariateSpecialization_of_isRealStable](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Algebra/MvPolynomial/Stable.lean)
-/
public abbrev MathlibExt.Algebra.MvPolynomialStable.MvPolynomial_isRealRooted_univariateSpecialization_of_isRealStable_eq
  [DecidableEq σ]
  {i : σ}
  {p : MvPolynomial σ ℂ}
  {d : ℕ}
  {a : σ → ℂ}
-- given
  (h_p : p.IsRealStable)
  (h_monic : ∀ x, (univariateSpecialization i x p).Monic)
  (h_degree : ∀ x, (univariateSpecialization i x p).natDegree = d)
  (h_a : ∀ j, j ≠ i → (a j).im = 0) :
-- imply
  (univariateSpecialization i a p).IsRealRooted := by
-- proof
  apply p.isRealRooted_univariateSpecialization_of_isRealStable i h_p d h_monic h_degree a h_a

/--
[_root_.MvPolynomial.IsStable.sub_pderiv](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Algebra/MvPolynomial/Stable.lean)
-/
public abbrev MathlibExt.Algebra.MvPolynomialStable.MvPolynomial_IsStable_sub_pderiv_eq
  {p : MvPolynomial σ ℂ}
  {i : σ}
-- given
  (h_p : p.IsStable) :
-- imply
  (p - pderiv i p).IsStable := by
-- proof
  apply MvPolynomial.IsStable.sub_pderiv h_p i

/--
[_root_.MvPolynomial.IsRealStable.sub_pderiv](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Algebra/MvPolynomial/Stable.lean)
-/
public abbrev MathlibExt.Algebra.MvPolynomialStable.MvPolynomial_IsRealStable_sub_pderiv_eq
  {p : MvPolynomial σ ℂ}
  {i : σ}
-- given
  (h_p : p.IsRealStable) :
-- imply
  (p - pderiv i p).IsRealStable := by
-- proof
  apply MvPolynomial.IsRealStable.sub_pderiv h_p i

/--
[_root_.MvPolynomial.IsStable.mixedDifferential](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Algebra/MvPolynomial/Stable.lean)
-/
public abbrev MathlibExt.Algebra.MvPolynomialStable.MvPolynomial_IsStable_mixedDifferential_eq
  {p : MvPolynomial σ ℂ}
  {l_indices : List σ}
-- given
  (h_p : p.IsStable) :
-- imply
  (p.mixedDifferential l_indices).IsStable := by
-- proof
  apply MvPolynomial.IsStable.mixedDifferential h_p l_indices

/--
[_root_.MvPolynomial.IsRealStable.mixedDifferential](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Algebra/MvPolynomial/Stable.lean)
-/
public abbrev MathlibExt.Algebra.MvPolynomialStable.MvPolynomial_IsRealStable_mixedDifferential_eq
  {p : MvPolynomial σ ℂ}
  {l_indices : List σ}
-- given
  (h_p : p.IsRealStable) :
-- imply
  (p.mixedDifferential l_indices).IsRealStable := by
-- proof
  apply MvPolynomial.IsRealStable.mixedDifferential h_p l_indices


-- created on 2026-10-20
-- updated on 2026-12-22
