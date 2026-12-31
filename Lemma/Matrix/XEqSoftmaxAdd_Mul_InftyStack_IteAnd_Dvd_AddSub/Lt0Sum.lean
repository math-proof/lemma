import Lemma.Matrix.BandPart.eq.Stack_IteAnd_And_Dvd_AddSub
import Lemma.Matrix.XEqSoftmaxSub_Mul_InftyDiv_TSum₁.All_Any_Get
import Mathlib.LinearAlgebra.Matrix.Defs
import Class.Analysis.SpecialFunctions.Exponential
import Lemma.Vector.SumGetSlice.eq.Sum_Get_GetIndices
import Lemma.Vector.GetIndices.eq.AddToNatAdd_Mul_DivSub1Sign_2.of.Gt_0
import Lemma.Nat.LtAdd_Mul.of.Lt_DivSubAddSub1.Gt_0
import Lemma.Hyperreal.XEq.of.Eq
import Lemma.Matrix.Lt0Sum.is.LtToNat_Min_AddAdd
import Def.Matrix.Matrix
open Matrix Hyperreal List Vector Int Nat
open scoped Matrix Transpose
set_option maxHeartbeats 800000


private lemma filter_sum_shift
  [AddCommMonoid M] [NeZero (d : ℕ)]
  {n l u β ζ : ℕ}
  {i : Fin n}
-- given
  (h_b1 : (i.val : ℤ) < (β : ℤ) + l)
  (h_b2 : ((β : ℤ) - i.val + ((l - 1 : ℕ) : ℤ)) % d = 0)
  (h_b3 : ∀ j : ℕ, ((i.val : ℤ) < j + l) → (∀ _ : ((j : ℤ) - i.val + ((l - 1 : ℕ) : ℤ)) % d = 0, β ≤ j))
  (h_ζ : ζ = n ⊓ (i.val + u))
  (g : Fin n → M) :
-- imply
  ∑ j ∈ Finset.univ.filter (fun j : Fin n => (i.val : ℤ) < (j.val : ℤ) + l ∧ (j.val : ℤ) < (i.val : ℤ) + u ∧
        ((j.val : ℤ) - i.val + ((l - 1 : ℕ) : ℤ)) % d = 0),
    g[j] =
      ∑ m : Fin ((ζ - β + d - 1) / d), g ⟨β + m * d, Nat.lt_of_lt_of_le (LtAdd_Mul.of.Lt_DivSubAddSub1.Gt_0 (NeZero.pos d) m.2) (by rw [h_ζ]; exact Nat.min_le_left _ _)⟩ := by
-- proof
  symm
  apply Finset.sum_bij (fun (m : Fin ((ζ - β + d - 1) / d)) _ =>
    (⟨β + m.val * d, Nat.lt_of_lt_of_le (LtAdd_Mul.of.Lt_DivSubAddSub1.Gt_0 (NeZero.pos d) m.2) (by rw [h_ζ]; exact Nat.min_le_left _ _)⟩ : Fin n))
  ·
    intro m _
    have h := LtAdd_Mul.of.Lt_DivSubAddSub1.Gt_0 (NeZero.pos d) m.2
    have h_ζle : ζ ≤ i.val + u := by rw [h_ζ]; exact Nat.min_le_right _ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨by push_cast; nlinarith [Nat.zero_le (m.val * d), h_b1], by omega, ?_⟩
    rw [show (((β + m.val * d : ℕ) : ℤ) - i.val + ((l - 1 : ℕ) : ℤ)) =
        (β : ℤ) - i.val + ((l - 1 : ℕ) : ℤ) + (m.val : ℤ) * d by push_cast; ring,
      Int.add_mul_emod_self_right, h_b2]
  ·
    intro m _ m' _ h
    simp only [Fin.mk.injEq, add_right_inj] at h
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right (NeZero.pos d) h)
  ·
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    obtain ⟨h1, h2, h3⟩ := hj
    have hbj : β ≤ j.val := h_b3 j.val h1 h3
    have hdvd : (d : ℤ) ∣ ((j.val - β : ℕ) : ℤ) := by
      rw [Nat.cast_sub hbj]
      have e1 := Int.dvd_of_emod_eq_zero h3
      have e2 := Int.dvd_of_emod_eq_zero h_b2
      have := dvd_sub e1 e2
      rwa [show (j.val : ℤ) - i.val + ((l - 1 : ℕ) : ℤ) - ((β : ℤ) - i.val + ((l - 1 : ℕ) : ℤ)) = (j.val : ℤ) - β by ring] at this
    have hdvd' : d ∣ j.val - β := Int.natCast_dvd_natCast.mp hdvd
    have hjb : (j.val - β) / d * d = j.val - β := Nat.div_mul_cancel hdvd'
    have hlt : j.val < ζ := by
      simpa only [h_ζ] using Nat.lt_min.mpr ⟨j.2, by omega⟩
    refine ⟨⟨(j.val - β) / d, ?_⟩, Finset.mem_univ _, Fin.ext (by simp only; omega)⟩
    rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (NeZero.pos d), Nat.add_mul, one_mul, hjb]
    omega
  ·
    intros
    rfl

private lemma slice_sum_shift
  [AddCommMonoid M] [NeZero (d : ℕ)]
  {n β ζ : ℕ}
-- given
  (h_βζ : β ≤ ζ) (h_ζn : ζ ≤ n)
  (g : Fin n → M) :
-- imply
  (∑ m : Fin ((ζ - β + d - 1) / d),
      g ⟨β + m * d, by have := LtAdd_Mul.of.Lt_DivSubAddSub1.Gt_0 (NeZero.pos d) m.2; omega⟩)
    = g[β:ζ:d].sum := by
-- proof
  rw [SumGetSlice.eq.Sum_Get_GetIndices.fun g ⟨(β : ℤ), (ζ : ℤ), (d : ℤ)⟩]
  have hlen : (⟨(β : ℤ), (ζ : ℤ), (d : ℤ)⟩ : Slice).length n = (ζ - β + d - 1) / d := by
    have := NeZero.pos d
    unfold Slice.length
    rw [Nat.EqAdd_Mul_DivSub1Sign_2, Nat.EqAdd_Mul_DivSub1Sign_2]
    simp only [Int.toNat_natCast]
    simp only [Nat.min_eq_left h_ζn]
    rw [← Nat.cast_sub h_βζ]
    have hceil := Ceil.eq.DivAddSub_1 (ζ - β) d (α := ℚ)
    rw [hceil]
    rw [ToNatDiv.eq.DivToNat]
    have : (↑d - 1 + ↑(ζ - β) : ℤ).toNat = d - 1 + (ζ - β) := by omega
    rw [this]
    rw [show d - 1 + (ζ - β) = ζ - β + d - 1 by omega]
  refine Finset.sum_bij
    (fun (m : Fin ((ζ - β + d - 1) / d)) _ =>
      (⟨m.val, by simpa only [hlen] using m.isLt⟩ :
        Fin ((⟨(β : ℤ), (ζ : ℤ), (d : ℤ)⟩ : Slice).length n)))
    (by intro m _; exact Finset.mem_univ _) ?_ ?_ ?_
  ·
    intro m₁ _ m₂ _ h
    exact Fin.ext (by simpa using congrArg Fin.val h)
  ·
    intro b _
    refine ⟨⟨b.val, by simpa only [← hlen] using b.isLt⟩, Finset.mem_univ _, ?_⟩
    exact Fin.ext rfl
  ·
    intro m _
    congr 1
    apply Fin.ext
    rw [GetIndices.eq.AddToNatAdd_Mul_DivSub1Sign_2.of.Gt_0.fun (NeZero.pos d)]
    rw [Nat.EqAdd_Mul_DivSub1Sign_2]
    simp only [Int.toNat_natCast]
    rw [Nat.mul_comm]

/--
The dilated band-masked softmax matrix equals, infinitesimally, the entrywise masked softmax:
an entry `(i, j)` survives exactly when `j - i` lies in the inclusive band `[-l, u]` and
`d` divides `j - i + l`, in which case it is `A[i][j].exp` divided by the sum of exponentials
over the dilated row slice from `β[i]` to `ζ[i]`, and is zero otherwise.
-/
@[path]
private lemma main
  [NeZero (d : ℕ)]
  {n l u : ℕ}
-- given
  (h_pos : 0 < ((𝟙[n, n] : ℝ ^ (n × n)).band_part l u d).sum₁)
  (A : ℝ ^ (n × n)) :
-- imply
  ((A : ℝ* ^ (n × n)) + ((𝟙[n, n] : ℝ* ^ (n × n)).band_part l u d - (𝟙[n, n] : ℝ* ^ (n × n))) * ∞).softmax ≈
    A.exp.band_part l u d / (([i < n] A[i][((i : ℤ) - l) ⊔ ((i : ℤ) - l) % d:(n ⊓ ((i : ℕ) + u + 1) : ℕ):d].exp.sum : Fin n → ℝ) :
      Fin 1 → Fin n → ℝ)ᵀ := by
-- proof
  intro i j
  let β (i : Fin n) : ℕ := (((i : ℤ) - l) ⊔ ((i : ℤ) - l) % d).toNat
  let ζ (i : Fin n) : ℕ := n ⊓ ((i : ℕ) + u + 1)
  have h_d : 0 < d := NeZero.pos d
  have h_β (i : Fin n) : (β i : ℤ) = ((i : ℤ) - l) ⊔ ((i : ℤ) - l) % d := by
    have hnn : 0 ≤ ((i : ℤ) - l) ⊔ ((i : ℤ) - l) % d :=
      (Int.emod_nonneg _ (by exact_mod_cast NeZero.ne d)).trans (le_max_right _ _)
    simp only [β]
    exact Int.toNat_of_nonneg hnn
  have h_ζ (i : Fin n) : ζ i = n ⊓ ((i : ℕ) + u + 1) := by
    simp [ζ]
  have h_ne (i : Fin n) : β i < ζ i := by
    have : NeZero n := ⟨(Fin.pos i).ne'⟩
    exact LtToNat_Min_AddAdd.of.Lt0Sum (i := i) (h_pos i)
  have h_ζn' (i : Fin n) : ζ i ≤ n := by
    simpa only [h_ζ i] using n.min_le_left ((i : ℕ) + u + 1)
  have h_ζle' (i : Fin n) : ζ i ≤ (i : ℕ) + u + 1 := by
    simpa only [h_ζ i] using n.min_le_right ((i : ℕ) + u + 1)
  have hbound1 : ∀ i : Fin n, (i.val : ℤ) < (β i : ℤ) + (l + 1) := by
    intro i
    have hle : ((i.val : ℤ) - l) ≤ (β i : ℤ) := by
      simpa only [h_β i] using le_sup_left
    omega
  have hbound2 : ∀ i : Fin n, ((β i : ℤ) - i.val + (l : ℤ)) % d = 0 := by
    intro i
    have h1 : (((i.val : ℤ) - l) ⊔ ((i.val : ℤ) - l) % d - ((i.val : ℤ) - l)) % d = 0 := by
      obtain h | h := le_total (((i.val : ℤ) - l) % d) ((i.val : ℤ) - l)
      ·
        rw [sup_eq_left.mpr h]
        simp
      ·
        rw [sup_eq_right.mpr h]
        rw [Int.sub_emod, Int.emod_emod]
        simp
    have hsub : (β i : ℤ) - i.val + (l : ℤ) =
        ((i.val : ℤ) - l) ⊔ ((i.val : ℤ) - l) % d - ((i.val : ℤ) - l) := by
      rw [h_β i]
      ring
    rwa [hsub]
  have hbound3 : ∀ i : Fin n, ∀ j : ℕ, ((i.val : ℤ) < j + (l + 1)) →
      (((j : ℤ) - i.val + (l : ℤ)) % d = 0) → β i ≤ j := by
    intro i j hj hmod
    set a : ℤ := (i.val : ℤ) - l with ha
    have haj : a ≤ (j : ℤ) := by rw [ha]; omega
    have hmod' : ((j : ℤ) - a) % d = 0 := by
      rw [← hmod, ha]
      congr 1
      ring
    have hβa : (β i : ℤ) = a ⊔ a % d := by
      rw [h_β i]
    obtain ha0 | ha0 := lt_or_ge a 0
    ·
      have hle : a ≤ a % d := by
        have := a.emod_nonneg (show (d : ℤ) ≠ 0 by omega)
        omega
      have hβi : (β i : ℤ) = a % d := by rw [hβa, max_eq_right hle]
      have hjeq : (j : ℤ) % d = a % d :=
        Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd (Int.dvd_of_emod_eq_zero hmod'))
      have hjd : (j : ℤ) % d ≤ (j : ℤ) := by
        obtain hlt | hge := lt_or_ge (j : ℤ) d
        ·
          rw [Int.emod_eq_of_lt (by positivity) hlt]
        ·
          have hd0 : (0 : ℤ) < (d : ℤ) := by exact_mod_cast h_d
          have := Int.emod_lt_of_pos (j : ℤ) hd0
          omega
      have : (β i : ℤ) ≤ (j : ℤ) := by rwa [hβi, ← hjeq]
      exact_mod_cast this
    ·
      have hle : a % d ≤ a := by
        obtain hlt | hge := lt_or_ge a d
        ·
          rw [Int.emod_eq_of_lt ha0 hlt]
        ·
          have hd0 : (0 : ℤ) < (d : ℤ) := by exact_mod_cast h_d
          have := a.emod_lt_of_pos hd0
          omega
      have hβi : (β i : ℤ) = a := by rw [hβa, max_eq_left hle]
      have : (β i : ℤ) ≤ (j : ℤ) := by rwa [hβi]
      exact_mod_cast this
  have hne : ∀ i : Fin n, ∃ j : Fin n,
      -(l : ℤ) ≤ (j : ℤ) - (i : ℤ) ∧
      (j : ℤ) - (i : ℤ) ≤ (u : ℤ) ∧
      (d : ℤ) ∣ (j : ℤ) - (i : ℤ) + (l : ℤ) := by
    intro i
    refine ⟨⟨β i, ?_⟩, ?_, ?_, ?_⟩
    ·
      exact lt_of_lt_of_le (h_ne i) (h_ζn' i)
    ·
      have h := hbound1 i
      change -(l : ℤ) ≤ (β i : ℤ) - (i : ℤ)
      omega
    ·
      have hmin : β i < (i : ℕ) + u + 1 := lt_of_lt_of_le (h_ne i) (h_ζle' i)
      change (β i : ℤ) - (i : ℤ) ≤ (u : ℤ)
      omega
    ·
      exact Int.dvd_of_emod_eq_zero (hbound2 i)
  let Ξ : Bool ^ (n × n) := Matrix.of fun p q =>
    decide (-(l : ℤ) ≤ (q : ℤ) - p ∧ (q : ℤ) - p ≤ u ∧ (d : ℤ) ∣ (q : ℤ) - p + l)
  have hΞ : ∀ p : Fin n, ∃ q : Fin n, Ξ[p][q] := by
    intro p
    obtain ⟨q, hq⟩ := hne p
    exact ⟨q, decide_eq_true hq⟩
  have hM : (𝟙[n, n] : ℝ* ^ (n × n)).band_part l u d = (Ξ : ℝ* ^ (n × n)) := by
    ext p q
    simp only [Ξ, BandPart.eq.Stack_IteAnd_And_Dvd_AddSub, Matrix.of_apply]
    split
    ·
      rename_i h
      rw [decide_eq_true h]
      simp
    ·
      rename_i h
      rw [decide_eq_false h]
      simp
  rw [hM]
  have hbr :
    ((A : ℝ* ^ (n × n)) - ((𝟙[n, n] : ℝ* ^ (n × n)) - (Ξ : ℝ* ^ (n × n))) * ∞) =
      ((A : ℝ* ^ (n × n)) + ((Ξ : ℝ* ^ (n × n)) - (𝟙[n, n] : ℝ* ^ (n × n))) * ∞) := by
    ext i j
    change (A : ℝ* ^ (n × n)) i j - ((𝟙[n, n] : ℝ* ^ (n × n)) - (Ξ : ℝ* ^ (n × n))) i j * ∞ =
      (A : ℝ* ^ (n × n)) i j + ((Ξ : ℝ* ^ (n × n)) - (𝟙[n, n] : ℝ* ^ (n × n))) i j * ∞
    simp only [Matrix.sub_apply, Matrix.of_apply, Nat.cast_one]
    ring
  have h4 := XEqSoftmaxSub_Mul_InftyDiv_TSum₁.All_Any_Get A hΞ i j
  rw [hbr] at h4
  refine h4.trans (XEq.of.Eq ?_)
  let E : ℝ ^ (n × n) := Matrix.of fun (p : Fin n) (q : Fin n) =>
    if -(l : ℤ) ≤ (q : ℤ) - (p : ℤ) ∧
        (q : ℤ) - (p : ℤ) ≤ (u : ℤ) ∧
        (d : ℤ) ∣ (q : ℤ) - (p : ℤ) + (l : ℤ) then
      Real.exp (A p q)
    else 0
  have hiff (k : Fin n) :
    (-(l : ℤ) ≤ (k : ℤ) - (i : ℤ) ∧
        (k : ℤ) - (i : ℤ) ≤ (u : ℤ) ∧
        (d : ℤ) ∣ (k : ℤ) - (i : ℤ) + (l : ℤ)) ↔
      ((i.val : ℤ) < (k.val : ℤ) + (l + 1) ∧
        (k.val : ℤ) < (i.val : ℤ) + (u + 1) ∧
        ((k.val : ℤ) - (i.val : ℤ) + (l : ℤ)) % d = 0) := by
    constructor
    ·
      rintro ⟨h1, h2, h3⟩
      exact ⟨by omega, by omega, Int.dvd_iff_emod_eq_zero.mp h3⟩
    ·
      rintro ⟨h1, h2, h3⟩
      exact ⟨by omega, by omega, Int.dvd_of_emod_eq_zero h3⟩
  have hEsum : (E i).sum =
      A[i][((i : ℤ) - l) ⊔ ((i : ℤ) - l) % d:ζ i:d].exp.sum := by
    rw [← h_β i]
    have hstep : (E i).sum =
        ∑ k ∈ Finset.univ.filter (fun k : Fin n =>
          (i.val : ℤ) < (k.val : ℤ) + (l + 1) ∧
          (k.val : ℤ) < (i.val : ℤ) + (u + 1) ∧
          ((k.val : ℤ) - (i.val : ℤ) + (l : ℤ)) % d = 0), Real.exp (A i k) := by
      symm
      rw [Finset.sum_filter]
      simp only [E, Matrix.of_apply, Function.sum, finsum_eq_sum_of_fintype]
      apply Finset.sum_congr rfl
      intro k _
      simp only [hiff k]
    rw [hstep]
    have hshift := filter_sum_shift (l := l + 1) (u := u + 1) (d := d)
      (β := β i) (ζ := ζ i) (i := i) (hbound1 i)
      (by simpa using hbound2 i) (by simpa using hbound3 i)
      (by simp only [h_ζ i, Nat.add_assoc]) (fun k : Fin n => Real.exp (A i k))
    simp only [GetElem.fin, Nat.add_sub_cancel] at hshift
    push_cast at hshift
    rw [hshift]
    refine (slice_sum_shift (β := β i) (ζ := ζ i) (d := d) (n := n)
      (g := fun k : Fin n => Real.exp (A i k))
      (le_of_lt (h_ne i)) (h_ζn' i)).trans ?_
    rfl
  have he : A.exp ⊙ Ξ = E := by
    ext p q
    simp only [Ξ, E, Matrix.hadamard_apply, Matrix.of_apply, Matrix.exp, Exp.exp]
    split
    ·
      rename_i h
      rw [decide_eq_true h]
      simp
    ·
      rename_i h
      rw [decide_eq_false h]
      simp
  rw [he]
  change ((E i j / (E i).sum : ℝ) : ℝ*) =
    ↑(A.exp.band_part l u d i j / A[i][((i : ℤ) - l) ⊔ ((i : ℤ) - l) % d:ζ i:d].exp.sum)
  rw [hEsum, BandPart.eq.Stack_IteAnd_And_Dvd_AddSub]
  rfl


-- created on 2026-12-17
-- updated on 2026-12-25
