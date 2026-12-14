import Def.Matrix.Matrix
import Def.LinearAlgebra.Matrix.Exp
import Mathlib.LinearAlgebra.Matrix.Defs
import Theorem.Matrix.Eq_Div.Type.Type.Type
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
open Fin Int Nat Matrix Hyperreal Vector
open scoped Matrix
set_option maxHeartbeats 800000


private lemma mask_eq
  {n : ℕ} [NeZero (l : ℕ)] [NeZero (u : ℕ)]
-- given
  (i j : Fin n) :
-- imply
  (((𝟙[n, n] : ℝ* ^ [n, n]).band_part (l - 1) (u - 1) d) i j - 1) * ∞ =
    if decide (-((l - 1 : ℕ) : ℤ) ≤ (j : ℤ) - (i : ℤ) ∧
        (j : ℤ) - (i : ℤ) ≤ ((u - 1 : ℕ) : ℤ) ∧
        (d : ℤ) ∣ (j : ℤ) - (i : ℤ) + ((l - 1 : ℕ) : ℤ)) then
      (0 : ℝ*)
    else
      -∞ := by
-- proof
  dsimp only [Matrix.band_part, Matrix.of_apply]
  split
  ·
    rename_i hcond
    have hdec :
      decide (-((l - 1 : ℕ) : ℤ) ≤ (j : ℤ) - (i : ℤ) ∧
          (j : ℤ) - (i : ℤ) ≤ ((u - 1 : ℕ) : ℤ) ∧
          (d : ℤ) ∣ (j : ℤ) - (i : ℤ) + ((l - 1 : ℕ) : ℤ)) = true := by
      apply decide_eq_true
      exact ⟨hcond.1, hcond.2.1, hcond.2.2⟩
    rw [hdec]
    simp
  ·
    rename_i hcond
    have hdec :
      decide (-((l - 1 : ℕ) : ℤ) ≤ (j : ℤ) - (i : ℤ) ∧
          (j : ℤ) - (i : ℤ) ≤ ((u - 1 : ℕ) : ℤ) ∧
          (d : ℤ) ∣ (j : ℤ) - (i : ℤ) + ((l - 1 : ℕ) : ℤ)) = false := by
      apply decide_eq_false
      intro hc
      exact hcond ⟨hc.1, hc.2.1, hc.2.2⟩
    rw [hdec]
    simp

private lemma sum_filter_shift
  [AddCommMonoid M]
  {n l u d β ζ : ℕ}
  {i : Fin n}
-- given
  (hd : d > 0)
  (hb1 : (i.val : ℤ) < (β : ℤ) + l)
  (hb2 : ((β : ℤ) - i.val + ((l - 1 : ℕ) : ℤ)) % d = 0)
  (hb3 : ∀ j : ℕ, ((i.val : ℤ) < j + l) → (∀ _ : ((j : ℤ) - i.val + ((l - 1 : ℕ) : ℤ)) % d = 0, β ≤ j))
  (hζ : ζ = n ⊓ (i.val + u))
  (g : Fin n → M) :
-- imply
  ∑ j ∈ Finset.univ.filter (fun j : Fin n => (i.val : ℤ) < (j.val : ℤ) + l ∧ (j.val : ℤ) < (i.val : ℤ) + u ∧
        ((j.val : ℤ) - i.val + ((l - 1 : ℕ) : ℤ)) % d = 0),
    g[j] =
      ∑ m : Fin ((ζ - β + d - 1) / d), g ⟨β + m * d, Nat.lt_of_lt_of_le (LtAdd_Mul.of.Lt_DivSubAddSub1.Gt_0 hd m.2) (by rw [hζ]; exact Nat.min_le_left _ _)⟩ := by
-- proof
  symm
  apply Finset.sum_bij (fun (m : Fin ((ζ - β + d - 1) / d)) _ =>
    (⟨β + m.val * d, Nat.lt_of_lt_of_le (LtAdd_Mul.of.Lt_DivSubAddSub1.Gt_0 hd m.2) (by rw [hζ]; exact Nat.min_le_left _ _)⟩ : Fin n))
  ·
    intro m _
    have h := LtAdd_Mul.of.Lt_DivSubAddSub1.Gt_0 hd m.2
    have hζle : ζ ≤ i.val + u := by rw [hζ]; exact Nat.min_le_right _ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨by push_cast; nlinarith [Nat.zero_le (m.val * d), hb1], by omega, ?_⟩
    rw [show (((β + m.val * d : ℕ) : ℤ) - i.val + ((l - 1 : ℕ) : ℤ)) =
        (β : ℤ) - i.val + ((l - 1 : ℕ) : ℤ) + (m.val : ℤ) * d by push_cast; ring,
      Int.add_mul_emod_self_right, hb2]
  ·
    intro m _ m' _ h
    simp only [Fin.mk.injEq, add_right_inj] at h
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hd h)
  ·
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    obtain ⟨h1, h2, h3⟩ := hj
    have hbj : β ≤ j.val := hb3 j.val h1 h3
    have hdvd : (d : ℤ) ∣ ((j.val - β : ℕ) : ℤ) := by
      rw [Nat.cast_sub hbj]
      have e1 := Int.dvd_of_emod_eq_zero h3
      have e2 := Int.dvd_of_emod_eq_zero hb2
      have := dvd_sub e1 e2
      rwa [show (j.val : ℤ) - i.val + ((l - 1 : ℕ) : ℤ) - ((β : ℤ) - i.val + ((l - 1 : ℕ) : ℤ)) = (j.val : ℤ) - β by ring] at this
    have hdvd' : d ∣ j.val - β := Int.natCast_dvd_natCast.mp hdvd
    have hjb : (j.val - β) / d * d = j.val - β := Nat.div_mul_cancel hdvd'
    have hlt : j.val < ζ := by
      simpa only [hζ] using Nat.lt_min.mpr ⟨j.2, by omega⟩
    refine ⟨⟨(j.val - β) / d, ?_⟩, Finset.mem_univ _, Fin.ext (by simp only; omega)⟩
    rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hd, Nat.add_mul, one_mul, hjb]
    omega
  ·
    intro _ _
    rfl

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
  (hne : ∀ i : Fin n, ∃ j : Fin n,
    -((l - 1 : ℕ) : ℤ) ≤ (j : ℤ) - (i : ℤ) ∧
    (j : ℤ) - (i : ℤ) ≤ ((u - 1 : ℕ) : ℤ) ∧
    (d : ℤ) ∣ (j : ℤ) - (i : ℤ) + ((l - 1 : ℕ) : ℤ))
  (A : ℝ ^ [n, n])
  (V : ℝ ^ [n, d_z]) :
-- imply
  let Ξ := (𝟙[n, n] : ℝ* ^ [n, n]).band_part (l - 1) (u - 1) d
  let E : ℝ ^ [n, n] := Matrix.of fun (p : Fin n) (q : Fin n) =>
    if decide (-((l - 1 : ℕ) : ℤ) ≤ (q : ℤ) - (p : ℤ) ∧
        (q : ℤ) - (p : ℤ) ≤ ((u - 1 : ℕ) : ℤ) ∧
        (d : ℤ) ∣ (q : ℤ) - (p : ℤ) + ((l - 1 : ℕ) : ℤ)) then
      Real.exp (A p q)
    else 0
  ∀ i a,
    (((Matrix.of fun (p : Fin n) (q : Fin n) => (A p q : ℝ*)) + (Ξ - (𝟙[n, n] : ℝ* ^ [n, n])) * ∞).softmax *
        Matrix.of fun (p : Fin n) (q : Fin d_z) => (V p q : ℝ*)) i a ≈
      ↑((E * V) i a / (E i).sum) := by
-- proof
  intro Ξ E i a
  have hl : 0 < l := NeZero.pos l
  have hu : 0 < u := NeZero.pos u
  let raw (j : Fin n) : ℝ := A i j
  let keep (j : Fin n) : Bool :=
    decide (-((l - 1 : ℕ) : ℤ) ≤ (j : ℤ) - (i : ℤ) ∧
      (j : ℤ) - (i : ℤ) ≤ ((u - 1 : ℕ) : ℤ) ∧
      (d : ℤ) ∣ (j : ℤ) - (i : ℤ) + ((l - 1 : ℕ) : ℤ))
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
  obtain ⟨j₀, hj₁, hj₂, hj₃⟩ := hne i
  have hkeep₀ : keep j₀ = true := by
    simp only [keep, decide_eq_true_iff]
    exact ⟨hj₁, hj₂, hj₃⟩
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

private lemma slice_sum
  [AddCommMonoid M]
  {n β ζ d : ℕ}
-- given
  (hβζ : β ≤ ζ) (hζn : ζ ≤ n) (h_d : d > 0)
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
    simp only [Nat.min_eq_left hζn]
    rw [← Nat.cast_sub hβζ]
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
Dilated sliding-window attention with band lower reach `l`, upper reach `u` and step `d`:
the softmax of `A + (Ξ - (𝟙[n, n] : ℝ* ^ [n, n])) * ∞`, with the dilated band `Ξ` keeping entry `(i, j)` when
`i - l ≤ j ≤ i + u` and the step `d` divides `j - i + l`, is infinitesimally close
to the sliced exponential-weighted average of the value rows
`β[i], β[i] + d, β[i] + 2d, …`
below `ζ[i] = min(n, i + u + 1)`, where `β[i] = max(i - l, (i - l) mod d)`,
provided every row of the dilated ones-band has a positive sum.

In the HuggingFace `transformers` sense (`config.sliding_window`), `window_size` is the
number of key positions a query attends to, including itself. The band keeps exactly the
integer offsets `j - i` in the inclusive interval `[-l, u]`, so `window_size` is determined
by `window_size = u - (-l) + 1 = l + u + 1` (`l` positions to the left, `u` to the right,
plus the query itself), and the dilation keeps `⌈window_size / d⌉` of those value rows per
query. For the usual causal sliding window (`u = 0`, `d = 1`) this reads
`window_size = l + 1`, i.e. `l = window_size - 1`.
-/
@[path]
private lemma main
  [AddCommMonoidWithOne α]
  [PartialOrder α]
  [ZeroLEOneClass α]
  [IsOrderedCancelAddMonoid α]
  [NeZero (1 : α)]
  [NeZero (d : ℕ)]
  {n d_z l u : ℕ}
-- given
  (hpos : 0 < ((𝟙[n, n] : α ^ [n, n]).band_part l u d)ᵀ.sum)
  (A : ℝ ^ [n, n])
  (V : ℝ ^ [n, d_z]) :
-- imply
  let β (i : Fin n) : ℕ := (((i : ℤ) - l) ⊔ ((i : ℤ) - l) % d).toNat
  let ζ (i : Fin n) : ℕ := n ⊓ ((i : ℕ) + u + 1)
  ((A : ℝ* ^ [n, n]) + ((𝟙[n, n] : ℝ* ^ [n, n]).band_part l u d - (𝟙[n, n] : ℝ* ^ [n, n])) * ∞).softmax *
    (V : ℝ* ^ [n, d_z]) ≈
    ↑([i < n] (A[i][β[i]:ζ[i]:d].softmax ᵥ* V[β[i]:ζ[i]:d]) : ℝ ^ [n, d_z]) := by
-- proof
  intro β ζ
  have h_β (i : Fin n) : (β[i] : ℤ) = ((i : ℤ) - l) ⊔ ((i : ℤ) - l) % d := by
    have hnn : 0 ≤ ((i : ℤ) - l) ⊔ ((i : ℤ) - l) % d :=
      (Int.emod_nonneg _ (by exact_mod_cast NeZero.ne d)).trans (le_max_right _ _)
    simp only [β, GetElem.fin]
    exact Int.toNat_of_nonneg hnn
  have h_ζ (i : Fin n) : ζ[i] = n ⊓ ((i : ℕ) + u + 1) := by
    simp [ζ]
  have h_ne (i : Fin n) : β[i] < ζ[i] := by
    have : NeZero n := ⟨(Fin.pos i).ne'⟩
    exact LtToNat_Min_AddAdd.of.Lt0Sum (i := i) <| by
      have hcomp : 0 < (((𝟙[n, n] : α ^ [n, n]).band_part l u d)ᵀ.sum) i := hpos i
      have hsum : (((𝟙[n, n] : α ^ [n, n]).band_part l u d)ᵀ.sum) i =
          ((𝟙[n, n] : α ^ [n, n]).band_part l u d i).sum := by
        unfold Function.sum
        have hfin : (∑ᶠ a : Fin n, ((𝟙[n, n] : α ^ [n, n]).band_part l u d)ᵀ a) =
            ∑ a : Fin n, ((𝟙[n, n] : α ^ [n, n]).band_part l u d)ᵀ a :=
          finsum_eq_sum_of_fintype _
        rw [hfin]
        erw [Finset.sum_apply]
        rw [finsum_eq_sum_of_fintype]
        simp only [Matrix.transpose_apply]
      rwa [hsum] at hcomp
  intro i a
  have hd : 0 < d := NeZero.pos d
  have hζn' (i : Fin n) : ζ[i] ≤ n := by
    simpa only [h_ζ i] using Nat.min_le_left n ((i : ℕ) + u + 1)
  have hζle' (i : Fin n) : ζ[i] ≤ (i : ℕ) + u + 1 := by
    simpa only [h_ζ i] using Nat.min_le_right n ((i : ℕ) + u + 1)
  have hbound1 : ∀ i : Fin n, (i.val : ℤ) < (β[i] : ℤ) + (l + 1) := by
    intro i
    have hle : ((i.val : ℤ) - l) ≤ (β[i] : ℤ) := by
      simpa only [h_β i] using le_sup_left
    omega
  have hbound2 : ∀ i : Fin n, ((β[i] : ℤ) - i.val + (l : ℤ)) % d = 0 := by
    intro i
    have h1 : (((i.val : ℤ) - l) ⊔ ((i.val : ℤ) - l) % d -
        ((i.val : ℤ) - l)) % d = 0 := by
      obtain h | h := le_total (((i.val : ℤ) - l) % d) ((i.val : ℤ) - l)
      ·
        rw [sup_eq_left.mpr h]
        simp
      ·
        rw [sup_eq_right.mpr h]
        rw [Int.sub_emod, Int.emod_emod]
        simp
    have hsub : (β[i] : ℤ) - i.val + (l : ℤ) =
        ((i.val : ℤ) - l) ⊔ ((i.val : ℤ) - l) % d - ((i.val : ℤ) - l) := by
      rw [h_β i]
      ring
    rwa [hsub]
  have hb1 := hbound1 i
  have hb2 := hbound2 i
  have hb3 : ∀ j : ℕ, ((i.val : ℤ) < j + (l + 1)) →
      (∀ _ : ((j : ℤ) - i.val + (l : ℤ)) % d = 0, β[i] ≤ j) := by
    intro j hj hmod
    set a : ℤ := (i.val : ℤ) - l with ha
    have haj : a ≤ (j : ℤ) := by rw [ha]; omega
    have hmod' : ((j : ℤ) - a) % d = 0 := by
      rw [← hmod, ha]
      congr 1
      ring
    have hβa : (β[i] : ℤ) = a ⊔ a % d := by
      rw [h_β i]
    obtain ha0 | ha0 := lt_or_ge a 0
    ·
      have hle : a ≤ a % d := by
        have := Int.emod_nonneg a (show (d : ℤ) ≠ 0 by omega)
        omega
      have hβi : (β[i] : ℤ) = a % d := by rw [hβa, max_eq_right hle]
      have hjeq : (j : ℤ) % d = a % d :=
        Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd (Int.dvd_of_emod_eq_zero hmod'))
      have hjd : (j : ℤ) % d ≤ (j : ℤ) := by
        obtain hlt | hge := lt_or_ge (j : ℤ) d
        ·
          rw [Int.emod_eq_of_lt (by positivity) hlt]
        ·
          have hd0 : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
          have := Int.emod_lt_of_pos (j : ℤ) hd0
          omega
      have : (β[i] : ℤ) ≤ (j : ℤ) := by rwa [hβi, ← hjeq]
      exact_mod_cast this
    ·
      have hle : a % d ≤ a := by
        obtain hlt | hge := lt_or_ge a d
        ·
          rw [Int.emod_eq_of_lt ha0 hlt]
        ·
          have hd0 : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
          have := Int.emod_lt_of_pos a hd0
          omega
      have hβi : (β[i] : ℤ) = a := by rw [hβa, max_eq_left hle]
      have : (β[i] : ℤ) ≤ (j : ℤ) := by rwa [hβi]
      exact_mod_cast this
  have hne : ∀ i : Fin n, ∃ j : Fin n,
      -(l : ℤ) ≤ (j : ℤ) - (i : ℤ) ∧
      (j : ℤ) - (i : ℤ) ≤ (u : ℤ) ∧
      (d : ℤ) ∣ (j : ℤ) - (i : ℤ) + (l : ℤ) := by
    intro i
    refine ⟨⟨β[i], ?_⟩, ?_, ?_, ?_⟩
    ·
      exact lt_of_lt_of_le (h_ne i) (hζn' i)
    ·
      have h := hbound1 i
      change -(l : ℤ) ≤ (β[i] : ℤ) - (i : ℤ)
      omega
    ·
      have hmin : β[i] < i.val + u + 1 := lt_of_lt_of_le (h_ne i) (hζle' i)
      change (β[i] : ℤ) - (i : ℤ) ≤ (u : ℤ)
      omega
    ·
      exact Int.dvd_of_emod_eq_zero (hbound2 i)
  have h := entrywise (l := l + 1) (u := u + 1) (d := d) (n := n) (d_z := d_z) hne A V i a
  refine h.trans (XEq.of.Eq ?_)
  have hiff (j : Fin n) :
    decide (-(l : ℤ) ≤ (j : ℤ) - (i : ℤ) ∧
        (j : ℤ) - (i : ℤ) ≤ (u : ℤ) ∧
        (d : ℤ) ∣ (j : ℤ) - (i : ℤ) + (l : ℤ)) =
      decide ((i.val : ℤ) < (j.val : ℤ) + (l + 1) ∧
        (j.val : ℤ) < (i.val : ℤ) + (u + 1) ∧
        ((j.val : ℤ) - (i.val : ℤ) + (l : ℤ)) % d = 0) := by
    if hq : (i.val : ℤ) < (j.val : ℤ) + (l + 1) ∧
        (j.val : ℤ) < (i.val : ℤ) + (u + 1) ∧
        ((j.val : ℤ) - (i.val : ℤ) + (l : ℤ)) % d = 0 then
      rw [decide_eq_true hq,
        decide_eq_true (show -(l : ℤ) ≤ (j : ℤ) - (i : ℤ) ∧
          (j : ℤ) - (i : ℤ) ≤ (u : ℤ) ∧
          (d : ℤ) ∣ (j : ℤ) - (i : ℤ) + (l : ℤ) by
          exact ⟨by omega, by omega, Int.dvd_of_emod_eq_zero hq.2.2⟩)]
    else
      rw [decide_eq_false hq,
        decide_eq_false (fun hc => hq ⟨by omega, by omega,
          Int.dvd_iff_emod_eq_zero.mp hc.2.2⟩)]
  simp only [Matrix.mul_apply, Matrix.of_apply, Function.sum, finsum_eq_sum_of_fintype,
    Nat.add_sub_cancel, hiff]
  simp only [decide_eq_true_eq]
  have hβζ : β[i] ≤ ζ[i] := le_of_lt (h_ne i)
  have hζn : ζ[i] ≤ n := hζn' i
  have hnum :
    (∑ k : Fin n, (if (i.val : ℤ) < (k.val : ℤ) + (l + 1) ∧
          (k.val : ℤ) < (i.val : ℤ) + (u + 1) ∧
          ((k.val : ℤ) - (i.val : ℤ) + (l : ℤ)) % d = 0 then Real.exp (A i k) else 0) * V k a) =
      (A.exp[i][β[i]:ζ[i]:d] ᵥ* V[β[i]:ζ[i]:d]) a := by
    have hdot : (A.exp[i][β[i]:ζ[i]:d] ᵥ* V[β[i]:ζ[i]:d]) a =
        (fun k : Fin n => A.exp[i][k] * V k a)[β[i]:ζ[i]:d].sum := by
      simp only [vecMul, dotProduct, Function.sum, finsum_eq_sum_of_fintype,
        Function.getSliceFin, Matrix.getElem_apply, GetElem.fin]
    rw [hdot]
    simp only [ite_mul, MulZeroClass.zero_mul]
    rw [← Finset.sum_filter]
    have hshift := sum_filter_shift (i := i) (l := l + 1) (u := u + 1) (d := d) (β := β[i]) (ζ := ζ[i])
      hd hb1 hb2 hb3 (hζ := by simp only [h_ζ i, Nat.add_assoc]) (g := fun k : Fin n => Real.exp (A i k) * V k a)
    simp only [GetElem.fin, Nat.add_sub_cancel] at hshift
    push_cast at hshift
    rw [hshift]
    simpa only [Matrix.exp, Exp.exp, Matrix.getElem_apply, GetElem.fin] using slice_sum hβζ hζn hd (fun k => A.exp[i][k] * V k a)
  have hden :
    (∑ k : Fin n, if (i.val : ℤ) < (k.val : ℤ) + (l + 1) ∧
          (k.val : ℤ) < (i.val : ℤ) + (u + 1) ∧
          ((k.val : ℤ) - (i.val : ℤ) + (l : ℤ)) % d = 0 then Real.exp (A i k) else 0) =
      A.exp[i][β[i]:ζ[i]:d].sum := by
    rw [← Finset.sum_filter]
    have hshift := sum_filter_shift (i := i) (l := l + 1) (u := u + 1) (d := d) (β := β[i]) (ζ := ζ[i])
      hd hb1 hb2 hb3 (hζ := by simp only [h_ζ i, Nat.add_assoc]) (g := fun k : Fin n => Real.exp (A i k))
    simp only [GetElem.fin, Nat.add_sub_cancel] at hshift
    push_cast at hshift
    rw [hshift]
    simpa only [Matrix.exp, Exp.exp, Matrix.getElem_apply, GetElem.fin] using slice_sum hβζ hζn hd A.exp[i]
  rw [hnum, hden]
  simp only [Function.sum, finsum_eq_sum_of_fintype]
  let x := A[i][β[i]:ζ[i]:d]
  let Vs := V[β[i]:ζ[i]:d]
  have hsoft : (x.softmax ᵥ* Vs) a = (x.exp ᵥ* Vs / x.exp.sum) a := by
    unfold Function.softmax
    simp only [Function.exp, Matrix.vecMul, dotProduct, Function.sum, finsum_eq_sum_of_fintype]
    change (∑ t, (Exp.exp (x t) / (∑ t, Exp.exp (x t))) * Vs t a) =
      ((∑ t, Exp.exp (x t) * Vs t a) / (∑ t, Exp.exp (x t)))
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun t _ => ?_
    exact div_mul_eq_mul_div₀ (Exp.exp (x t)) (Vs t a) (∑ t, Exp.exp (x t))
  have hvec : x.exp = A.exp[i][β[i]:ζ[i]:d] := by
    funext t
    simp [x, Function.exp, Function.getSliceFin, Matrix.exp, Exp.exp, Matrix.getElem_apply]
  rw [hsoft, hvec]
  simp only [Vs, Function.sum, finsum_eq_sum_of_fintype, HDiv.hDiv]


-- created on 2026-12-06
-- updated on 2026-12-14
