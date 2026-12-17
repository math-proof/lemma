import Def.Matrix.Matrix
import Def.Matrix.Function
import Def.LinearAlgebra.Matrix.Exp
import Theorem.Matrix.Eq_Mul.Type.Type.Type
import Instance.LinearAlgebra.Matrix.IsClose
import Lemma.Vector.SumGetSlice.eq.Sum_Get_GetIndices
import Lemma.Vector.GetIndices.eq.AddToNatAdd_Mul_DivSub1Sign_2.of.Gt_0
import Lemma.Nat.LtAdd_Mul.of.Lt_DivSubAddSub1.Gt_0
import Lemma.Hyperreal.OfRealExp.eq.ExpOfReal
import Lemma.Hyperreal.XEq.of.Eq
import Lemma.Hyperreal.XEqSumS.of.All_XEq.OrAll_NotInfinite
import Lemma.Hyperreal.XEqDivS.of.XEq.XEq.NotInfinitesimal
import Lemma.Hyperreal.XEqExpAdd_NegInfty0
import Theorem.Matrix.EqGet.Type
import Lemma.Matrix.Lt0Sum.is.LtToNat_Min_AddAdd
import Instance.Coe.FunctionFin.FunctionFin1FunctionFin
import Instance.HDiv.MatrixFin.FunctionFin_FunctionFin1.MatrixFin
import Instance.Transpose.FunctionFin_Function.FunctionFin_Function
import Instance.Transpose.Matrix.Matrix
import Notation.Transpose
open Matrix Hyperreal List Vector Fin Int Nat
open scoped Matrix Transpose
set_option maxHeartbeats 800000


private lemma mask_eq
  [NeZero (l : ℕ)]
  [NeZero (u : ℕ)]
  {n : ℕ}
-- given
  (i j : Fin n) :
-- imply
  (((𝟙[n, n] : ℝ* ^ [n, n]).band_part (l - 1) (u - 1) d) i j - 1) * ∞ =
    if -((l - 1 : ℕ) : ℤ) ≤ (j : ℤ) - (i : ℤ) ∧
        (j : ℤ) - (i : ℤ) ≤ ((u - 1 : ℕ) : ℤ) ∧
        (d : ℤ) ∣ (j : ℤ) - (i : ℤ) + ((l - 1 : ℕ) : ℤ) then
      (0 : ℝ*)
    else
      -∞ := by
-- proof
  dsimp only [Matrix.band_part, Matrix.of_apply]
  if h : -((l - 1 : ℕ) : ℤ) ≤ (j : ℤ) - (i : ℤ) ∧
      (j : ℤ) - (i : ℤ) ≤ ((u - 1 : ℕ) : ℤ) ∧
      (d : ℤ) ∣ (j : ℤ) - (i : ℤ) + ((l - 1 : ℕ) : ℤ) then
    rw [ite_eq_left h, ite_eq_left h]
    simp
  else
    rw [ite_eq_right h, ite_eq_right h]
    simp

/--
The softmax of `A + (Ξ - (𝟙[n, n] : ℝ* ^ [n, n])) * ∞`, with the dilated band `Ξ` keeping entry `(i, j)` when
`i - l < j < i + u` and the step `d` divides `j - i + (l - 1)`, multiplied by `V`, is
infinitesimally close to the masked softmax average of `V` over those entries: each
output entry is the exponential-weighted average of the window entries with the step-`d`
divisibility restriction.
-/
private lemma entrywise
  [NeZero (l : ℕ)]
  [NeZero (u : ℕ)]
  {n d_z d : ℕ}
-- given
  (h_ne : ∀ i : Fin n, ∃ j : Fin n,
    -((l - 1 : ℕ) : ℤ) ≤ (j : ℤ) - (i : ℤ) ∧
    (j : ℤ) - (i : ℤ) ≤ ((u - 1 : ℕ) : ℤ) ∧
    (d : ℤ) ∣ (j : ℤ) - (i : ℤ) + ((l - 1 : ℕ) : ℤ))
  (A : ℝ ^ [n, n])
  (V : ℝ ^ [n, d_z]) :
-- imply
  let Ξ := (𝟙[n, n] : ℝ* ^ [n, n]).band_part (l - 1) (u - 1) d
  let E : ℝ ^ [n, n] := Matrix.of fun (p : Fin n) (q : Fin n) =>
    if -((l - 1 : ℕ) : ℤ) ≤ (q : ℤ) - (p : ℤ) ∧
        (q : ℤ) - (p : ℤ) ≤ ((u - 1 : ℕ) : ℤ) ∧
        (d : ℤ) ∣ (q : ℤ) - (p : ℤ) + ((l - 1 : ℕ) : ℤ) then
      Real.exp (A p q)
    else 0
  ∀ i a,
    (((Matrix.of fun (p : Fin n) (q : Fin n) => (A p q : ℝ*)) + (Ξ - (𝟙[n, n] : ℝ* ^ [n, n])) * ∞).softmax * Matrix.of fun (p : Fin n) (q : Fin d_z) => (V p q : ℝ*)) i a ≈
      ↑((E * V) i a / (E i).sum) := by
-- proof
  intro Ξ E i a
  have hl : 0 < l := NeZero.pos l
  have hu : 0 < u := NeZero.pos u
  let raw (j : Fin n) : ℝ := A i j
  let keep (j : Fin n) : Prop :=
    -((l - 1 : ℕ) : ℤ) ≤ (j : ℤ) - (i : ℤ) ∧
      (j : ℤ) - (i : ℤ) ≤ ((u - 1 : ℕ) : ℤ) ∧
      (d : ℤ) ∣ (j : ℤ) - (i : ℤ) + ((l - 1 : ℕ) : ℤ)
  let e (j : Fin n) : ℝ := if keep j then Real.exp (raw j) else 0
  let D : ℝ := ∑ j, e j
  let S : ℝ* ^ [n, n] :=
    (Matrix.of fun (p : Fin n) (q : Fin n) => (A p q : ℝ*)) + (Ξ - (𝟙[n, n] : ℝ* ^ [n, n])) * ∞
  let V' : ℝ* ^ [n, d_z] := Matrix.of fun (p : Fin n) (q : Fin d_z) => (V p q : ℝ*)
  change (S.softmax * V') i a ≈ ↑((E * V) i a / (E i).sum)
  have hS (j : Fin n) : S i j = ↑(raw j) + (Ξ i j - 1) * ∞ := by
    simp only [S, Matrix.add_apply, Matrix.sub_apply, Nat.cast_one, Matrix.mul_scalar_apply, raw,
      Matrix.of_apply]
  have hmask (j : Fin n) : (Ξ i j - 1) * ∞ = if keep j then (0 : ℝ*) else -∞ := by
    simp only [Ξ, keep]
    exact mask_eq (l := l) (u := u) i j
  have hexp (j : Fin n) : Exp.exp (S i j) ≈ ↑(e j) := by
    rw [hS j, hmask j]
    dsimp only [e]
    split_ifs with hkeep
    ·
      simp only [_root_.add_zero]
      exact XEq.of.Eq (by simpa [Exp.exp] using ExpOfReal.eq.OfRealExp (raw j))
    ·
      exact XEqExpAdd_NegInfty0 (raw j)
  obtain ⟨j₀, hj₁, hj₂, hj₃⟩ := h_ne i
  have hkeep₀ : keep j₀ := ⟨hj₁, hj₂, hj₃⟩
  have he₀ : e j₀ = Real.exp (raw j₀) := by
    simp [e, hkeep₀]
  have hnn (j : Fin n) : 0 ≤ e j := by
    simp [e]
    split
    ·
      exact (Real.exp_pos _).le
    ·
      rfl
  have hpos : 0 < D := by
    exact lt_of_lt_of_le (he₀.symm ▸ Real.exp_pos _)
      (Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ j₀))
  have hE : (E * V) i a / (E i).sum = ∑ j : Fin n, e j / D * V j a := by
    have h1 : (E * V) i a = ∑ j : Fin n, e j * V j a := by
      simp only [Matrix.mul_apply, E, Matrix.of_apply, e, keep, raw]
    have h2 : (E i).sum = D := by
      simp only [E, Matrix.of_apply, e, keep, raw, D, Function.sum,
        finsum_eq_sum_of_fintype]
    rw [h1, h2, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => (div_mul_eq_mul_div _ _ _).symm
  have hsumexp : (∑ j : Fin n, Exp.exp (S i j)) ≈ ↑D := by
    have hnot (j : Fin n) := NotInfinite (e j)
    have hsum := XEqSumS.of.All_XEq.OrAll_NotInfinite (Or.inl hnot) hexp
    refine hsum.trans (XEq.of.Eq ?_)
    have hDe : (∑ j : Fin n, e j) = D := rfl
    rw [← hDe]
    exact (map_sum Hyperreal.coeRingHom.toRingHom (fun j : Fin n => e j) Finset.univ).symm
  have hden : ¬(0 < ArchimedeanClass.mk (D : ℝ*)) :=
    NotInfinitesimal.of.Ne_0 (ne_of_gt hpos)
  have hdiv (j : Fin n) :
    Exp.exp (S i j) / ∑ j' : Fin n, Exp.exp (S i j') ≈ ↑(e j) / ↑D :=
    XEqDivS.of.XEq.XEq.NotInfinitesimal hden (hexp j) hsumexp
  have hweight (j : Fin n) : ↑(e j) / ↑D = ↑(e j / D) := rfl
  have hprod (j : Fin n) :
    ↑(e j) / ↑D * (V j a : ℝ*) = ↑(e j / D * V j a) := by
    rw [hweight j]
    rfl
  have hV (j : Fin n) : V' j a = (V j a : ℝ*) := by
    simp only [V', Matrix.of_apply]
  have hmul (j : Fin n) :
    Exp.exp (S i j) / (∑ j' : Fin n, Exp.exp (S i j')) * V' j a ≈
      ↑(e j) / ↑D * (V j a : ℝ*) := by
    rw [hV j]
    apply XEqMulS.of.XEq.XEq.Imp_XEqInvS.Imp_XEqInvS
    ·
      intro hinf
      exact absurd hinf (NotInfinite (V j a))
    ·
      intro hinf
      exact absurd hinf (NotInfinite (e j / D))
    ·
      exact hdiv j
    ·
      exact XEq.of.Eq rfl
  have hsoft (j : Fin n) :
    (S.softmax) i j = Exp.exp (S i j) / ∑ j' : Fin n, Exp.exp (S i j') := by
    unfold Matrix.softmax
    simp only [Matrix.of_apply]
    unfold Function.softmax HDiv.hDiv instHDivFintypeFun Exp.exp instExpPi
    dsimp
    rw [Function.sum, finsum_eq_sum_of_fintype]
    unfold HDiv.hDiv Exp.exp
    rfl
  have hmulM :
    (S.softmax * V') i a =
      ∑ j : Fin n,
        Exp.exp (S i j) / (∑ j' : Fin n, Exp.exp (S i j')) * V' j a := by
    simp [Matrix.mul_apply, hsoft]
  have hnotB (j : Fin n) :
    ¬(ArchimedeanClass.mk (↑(e j) / ↑D * (V j a : ℝ*)) < 0) := by
    rw [hprod j]
    exact NotInfinite _
  rw [hmulM]
  refine (XEqSumS.of.All_XEq.OrAll_NotInfinite (Or.inl hnotB) hmul).trans (XEq.of.Eq ?_)
  have hsum_eq : (∑ j : Fin n, ↑(e j) / ↑D * (V j a : ℝ*)) =
      ↑((E * V) i a / (E i).sum) := by
    rw [hE]
    simp_rw [hprod]
    exact (map_sum Hyperreal.coeRingHom.toRingHom
      (fun j : Fin n => e j / D * V j a) Finset.univ).symm
  simpa only [e, D, keep] using hsum_eq

private lemma filter_sum_shift
  [AddCommMonoid M]
  {n l u d β ζ : ℕ}
  {i : Fin n}
-- given
  (h_d : d > 0)
  (h_b1 : (i.val : ℤ) < (β : ℤ) + l)
  (h_b2 : ((β : ℤ) - i.val + ((l - 1 : ℕ) : ℤ)) % d = 0)
  (h_b3 : ∀ j : ℕ, ((i.val : ℤ) < j + l) → (∀ _ : ((j : ℤ) - i.val + ((l - 1 : ℕ) : ℤ)) % d = 0, β ≤ j))
  (h_ζ : ζ = n ⊓ (i.val + u))
  (g : Fin n → M) :
-- imply
  ∑ j ∈ Finset.univ.filter (fun j : Fin n => (i.val : ℤ) < (j.val : ℤ) + l ∧ (j.val : ℤ) < (i.val : ℤ) + u ∧
        ((j.val : ℤ) - i.val + ((l - 1 : ℕ) : ℤ)) % d = 0),
    g[j] =
      ∑ m : Fin ((ζ - β + d - 1) / d), g ⟨β + m * d, Nat.lt_of_lt_of_le (LtAdd_Mul.of.Lt_DivSubAddSub1.Gt_0 h_d m.2) (by rw [h_ζ]; exact Nat.min_le_left _ _)⟩ := by
-- proof
  symm
  apply Finset.sum_bij (fun (m : Fin ((ζ - β + d - 1) / d)) _ =>
    (⟨β + m.val * d, Nat.lt_of_lt_of_le (LtAdd_Mul.of.Lt_DivSubAddSub1.Gt_0 h_d m.2) (by rw [h_ζ]; exact Nat.min_le_left _ _)⟩ : Fin n))
  ·
    intro m _
    have h := LtAdd_Mul.of.Lt_DivSubAddSub1.Gt_0 h_d m.2
    have h_ζle : ζ ≤ i.val + u := by rw [h_ζ]; exact Nat.min_le_right _ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨by push_cast; nlinarith [Nat.zero_le (m.val * d), h_b1], by omega, ?_⟩
    rw [show (((β + m.val * d : ℕ) : ℤ) - i.val + ((l - 1 : ℕ) : ℤ)) =
        (β : ℤ) - i.val + ((l - 1 : ℕ) : ℤ) + (m.val : ℤ) * d by push_cast; ring,
      Int.add_mul_emod_self_right, h_b2]
  ·
    intro m _ m' _ h
    simp only [Fin.mk.injEq, add_right_inj] at h
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right h_d h)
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
    rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le h_d, Nat.add_mul, one_mul, hjb]
    omega
  ·
    intros
    rfl

private lemma slice_sum_shift
  [AddCommMonoid M]
  {n β ζ d : ℕ}
-- given
  (h_βζ : β ≤ ζ) (h_ζn : ζ ≤ n) (h_d : d > 0)
  (g : Fin n → M) :
-- imply
  (∑ m : Fin ((ζ - β + d - 1) / d),
      g ⟨β + m * d, by have := LtAdd_Mul.of.Lt_DivSubAddSub1.Gt_0 h_d m.2; omega⟩)
    = g[β:ζ:d].sum := by
-- proof
  rw [SumGetSlice.eq.Sum_Get_GetIndices.fun g ⟨(β : ℤ), (ζ : ℤ), (d : ℤ)⟩]
  have hlen : (⟨(β : ℤ), (ζ : ℤ), (d : ℤ)⟩ : Slice).length n = (ζ - β + d - 1) / d := by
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
    rw [GetIndices.eq.AddToNatAdd_Mul_DivSub1Sign_2.of.Gt_0.fun h_d]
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
  (h_pos : 0 < ((𝟙[n, n] : ℝ ^ [n, n]).band_part l u d).sum₁)
  (A : ℝ ^ [n, n]) :
-- imply
  ((A : ℝ* ^ [n, n]) + ((𝟙[n, n] : ℝ* ^ [n, n]).band_part l u d - (𝟙[n, n] : ℝ* ^ [n, n])) * ∞).softmax ≈
    (A.exp).band_part l u d / (([i < n] (A[i][((i : ℤ) - l) ⊔ ((i : ℤ) - l) % d:(n ⊓ ((i : ℕ) + u + 1) : ℕ):d].exp).sum : Fin n → ℝ) :
      Fin 1 → Fin n → ℝ)ᵀ := by
-- proof
  intro i j
  let β (i : Fin n) : ℕ := (((i : ℤ) - l) ⊔ ((i : ℤ) - l) % d).toNat
  let ζ (i : Fin n) : ℕ := n ⊓ ((i : ℕ) + u + 1)
  let V : ℝ ^ [n, 1] := fun p _ => if p = j then (1 : ℝ) else 0
  have hVj :
    (Matrix.of fun (p : Fin n) (q : Fin 1) =>
      ((V p q : ℝ) : ℝ*)) j 0 = 1 := by
    simp [V]
  have hVk (k : Fin n) (hk : k ≠ j) :
    (Matrix.of fun (p : Fin n) (q : Fin 1) =>
      ((V p q : ℝ) : ℝ*)) k 0 = 0 := by
    simp [V, hk]
  have hid :
    ((A : ℝ* ^ [n, n]) + ((𝟙[n, n] : ℝ* ^ [n, n]).band_part l u d - (𝟙[n, n] : ℝ* ^ [n, n])) * ∞).softmax i j =
      (((Matrix.of fun (p : Fin n) (q : Fin n) => (A p q : ℝ*)) + ((𝟙[n, n] : ℝ* ^ [n, n]).band_part l u d - (𝟙[n, n] : ℝ* ^ [n, n])) * ∞).softmax * Matrix.of fun (p : Fin n) (q : Fin 1) =>
        ((fun (p : Fin n) (_ : Fin 1) => if p = j then (1 : ℝ) else 0) p q : ℝ*)) i 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · rw [hVj, mul_one]
    ·
      intro k _ hk
      rw [hVk k hk, MulZeroClass.mul_zero]
    ·
      intro hj
      exact absurd (Finset.mem_univ j) hj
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
    simpa only [h_ζ i] using Nat.min_le_left n ((i : ℕ) + u + 1)
  have h_ζle' (i : Fin n) : ζ i ≤ (i : ℕ) + u + 1 := by
    simpa only [h_ζ i] using Nat.min_le_right n ((i : ℕ) + u + 1)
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
        have := Int.emod_nonneg a (show (d : ℤ) ≠ 0 by omega)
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
          have := Int.emod_lt_of_pos a hd0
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
  have h := entrywise (l := l + 1) (u := u + 1) (d := d) (n := n) (d_z := 1)
    hne A V i 0
  simp only [Nat.add_sub_cancel] at h
  refine (XEq.of.Eq hid).trans (h.trans (XEq.of.Eq ?_))
  simp only [Matrix.of_apply]
  let E : ℝ ^ [n, n] := Matrix.of fun (p : Fin n) (q : Fin n) =>
    if -(l : ℤ) ≤ (q : ℤ) - (p : ℤ) ∧
        (q : ℤ) - (p : ℤ) ≤ (u : ℤ) ∧
        (d : ℤ) ∣ (q : ℤ) - (p : ℤ) + (l : ℤ) then
      Real.exp (A p q)
    else 0
  have hEij : (E * V) i 0 =
      if (-(l : ℤ) ≤ (j : ℤ) - (i : ℤ) ∧
          (j : ℤ) - (i : ℤ) ≤ (u : ℤ) ∧
          (d : ℤ) ∣ (j : ℤ) - (i : ℤ) + (l : ℤ)) then
        Real.exp (A i j) else 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · simp [V, E, Matrix.of_apply]
    ·
      intro k _ hk
      simp [V, E, Matrix.of_apply, hk]
    ·
      intro hj
      exact absurd (Finset.mem_univ j) hj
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
      (A[i][((i : ℤ) - l) ⊔ ((i : ℤ) - l) % d:ζ i:d].exp).sum := by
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
      (β := β i) (ζ := ζ i) (i := i) h_d (hbound1 i)
      (by simpa using hbound2 i) (by simpa using hbound3 i)
      (by simp only [h_ζ i, Nat.add_assoc]) (fun k : Fin n => Real.exp (A i k))
    simp only [GetElem.fin, Nat.add_sub_cancel] at hshift
    push_cast at hshift
    rw [hshift]
    refine (slice_sum_shift (β := β i) (ζ := ζ i) (d := d) (n := n)
      (g := fun k : Fin n => Real.exp (A i k))
      (le_of_lt (h_ne i)) (h_ζn' i) h_d).trans ?_
    rfl
  have hRHS :
    ((A.exp).band_part l u d / (([i < n] (A[i][((i : ℤ) - l) ⊔ ((i : ℤ) - l) % d:(n ⊓ ((i : ℕ) + u + 1) : ℕ):d].exp).sum : Fin n → ℝ) :
      Fin 1 → Fin n → ℝ)ᵀ) i j =
      if (j : ℤ) - (i : ℤ) ∈ Set.Icc (-(l : ℤ)) (u : ℤ) ∧
        (d : ℤ) ∣ (j : ℤ) - (i : ℤ) + (l : ℤ) then
        A[i][j].exp / (A[i][((i : ℤ) - l) ⊔ ((i : ℤ) - l) % d:(n ⊓ ((i : ℕ) + u + 1) : ℕ):d].exp).sum
      else 0 := by
    have hdiv :
      ((A.exp).band_part l u d / (([i < n] (A[i][((i : ℤ) - l) ⊔ ((i : ℤ) - l) % d:(n ⊓ ((i : ℕ) + u + 1) : ℕ):d].exp).sum : Fin n → ℝ) :
        Fin 1 → Fin n → ℝ)ᵀ) i j =
        (A.exp).band_part l u d i j / (A[i][((i : ℤ) - l) ⊔ ((i : ℤ) - l) % d:(n ⊓ ((i : ℕ) + u + 1) : ℕ):d].exp).sum := rfl
    rw [hdiv]
    simp only [Matrix.band_part, Matrix.of_apply, Matrix.exp, Exp.exp]
    have hprop :
      (-(l : ℤ) ≤ (j : ℤ) - (i : ℤ) ∧
          (j : ℤ) - (i : ℤ) ≤ (u : ℤ) ∧
          (d : ℤ) ∣ (j : ℤ) - (i : ℤ) + (l : ℤ)) ↔
        ((j : ℤ) - (i : ℤ) ∈ Set.Icc (-(l : ℤ)) (u : ℤ) ∧
          (d : ℤ) ∣ (j : ℤ) - (i : ℤ) + (l : ℤ)) := by
      simp only [Set.mem_Icc, and_assoc]
    if h : -(l : ℤ) ≤ (j : ℤ) - (i : ℤ) ∧
        (j : ℤ) - (i : ℤ) ≤ (u : ℤ) ∧
        (d : ℤ) ∣ (j : ℤ) - (i : ℤ) + (l : ℤ) then
      rw [ite_eq_left h, ite_eq_left (hprop.mp h)]
      simp only [Matrix.getElem_apply, GetElem.fin]
    else
      rw [ite_eq_right h, ite_eq_right (fun hc => h (hprop.mpr hc))]
      simp
  have hband : (j : ℤ) - (i : ℤ) ∈ Set.Icc (-(l : ℤ)) (u : ℤ) ∧
      (d : ℤ) ∣ (j : ℤ) - (i : ℤ) + (l : ℤ) ↔
      (-(l : ℤ) ≤ (j : ℤ) - (i : ℤ) ∧
        (j : ℤ) - (i : ℤ) ≤ (u : ℤ) ∧
        (d : ℤ) ∣ (j : ℤ) - (i : ℤ) + (l : ℤ)) := by
    simp only [Set.mem_Icc, and_assoc]
  have hEq : (E * V) i 0 / (E i).sum =
      ((A.exp).band_part l u d / (([i < n] (A[i][((i : ℤ) - l) ⊔ ((i : ℤ) - l) % d:(n ⊓ ((i : ℕ) + u + 1) : ℕ):d].exp).sum : Fin n → ℝ) :
        Fin 1 → Fin n → ℝ)ᵀ) i j := by
    rw [hRHS, hEij, hEsum]
    if hc : (-(l : ℤ) ≤ (j : ℤ) - (i : ℤ) ∧
        (j : ℤ) - (i : ℤ) ≤ (u : ℤ) ∧
        (d : ℤ) ∣ (j : ℤ) - (i : ℤ) + (l : ℤ)) then
      rw [ite_eq_left (hband.mpr hc), ite_eq_left hc]
      simp only [ζ, Matrix.getElem_apply, GetElem.fin]
    else
      have hnot : ¬((j : ℤ) - (i : ℤ) ∈ Set.Icc (-(l : ℤ)) (u : ℤ) ∧
          (d : ℤ) ∣ (j : ℤ) - (i : ℤ) + (l : ℤ)) := fun h => hc (hband.mp h)
      rw [ite_eq_right hc, ite_eq_right hnot]
      simp
  rw [hEq]


-- created on 2026-12-17
