import Lemma.Matrix.BandPart.eq.Stack_IteAnd_And_Dvd_AddSub
import Lemma.Matrix.XEqSoftmaxSub_Mul_InftyDiv_TStack_SumExpGet.Lt0Sum₁BandPartGet1
import Def.Matrix.Matrix
import Def.Matrix.Function
import Class.Analysis.SpecialFunctions.Exponential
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
import Instance.Coe.FunctionFin.FunctionFin1FunctionFin
import Instance.HDiv.MatrixFin.FunctionFin_FunctionFin1.MatrixFin
import Instance.Transpose.FunctionFin_Function.FunctionFin_Function
import Instance.Transpose.Matrix.Matrix
import Notation.Transpose
open Fin Int Nat Matrix Hyperreal Vector
open scoped Matrix Transpose
set_option maxHeartbeats 800000


private lemma sum_filter_shift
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
    have hζle : ζ ≤ i.val + u := by rw [h_ζ]; exact Nat.min_le_right _ _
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

private lemma slice_sum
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
  have h_d : 0 < d := NeZero.pos d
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
    rw [GetIndices.eq.AddToNatAdd_Mul_DivSub1Sign_2.of.Gt_0.fun (NeZero.pos d)]
    rw [Nat.EqAdd_Mul_DivSub1Sign_2]
    simp only [Int.toNat_natCast]
    rw [Nat.mul_comm]

/--
Dilated sliding-window attention with band lower reach `l`, upper reach `u` and step `d`:
the softmax of `A + (Ξ - (𝟙[n, n] : ℝ* ^ (n × n))) * ∞`, with the dilated band `Ξ` keeping entry `(i, j)` when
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
  (h_sum : 0 < ((𝟙[n, n] : α ^ (n × n)).band_part l u d).sum₁)
  (A : ℝ ^ (n × n))
  (V : ℝ ^ (n × d_z)) :
-- imply
  let β (i : Fin n) : ℤ := ((i : ℤ) - l) ⊔ ((i : ℤ) - l) % d
  let ζ (i : Fin n) : ℕ := n ⊓ ((i : ℕ) + u + 1)
  ((A : ℝ* ^ (n × n)) + ((𝟙[n, n] : ℝ* ^ (n × n)).band_part l u d - (𝟙[n, n] : ℝ* ^ (n × n))) * ∞).softmax * (V : ℝ* ^ (n × d_z)) ≈
    ↑([i < n] (A[i][β[i]:ζ[i]:d].softmax ᵥ* V[β[i]:ζ[i]:d]) : ℝ ^ (n × d_z)) := by
-- proof
  intro βz ζ
  let β (i : Fin n) : ℕ := (((i : ℤ) - l) ⊔ ((i : ℤ) - l) % d).toNat
  have h_β (i : Fin n) : (β[i] : ℤ) = ((i : ℤ) - l) ⊔ ((i : ℤ) - l) % d := by
    have hnn : 0 ≤ ((i : ℤ) - l) ⊔ ((i : ℤ) - l) % d :=
      (Int.emod_nonneg _ (by exact_mod_cast NeZero.ne d)).trans (le_max_right _ _)
    simp only [β, GetElem.fin]
    exact Int.toNat_of_nonneg hnn
  have hβz (i : Fin n) : βz i = (β i : ℤ) := by
    simpa only [βz, GetElem.fin] using (h_β i).symm
  have h_ζ (i : Fin n) : ζ[i] = n ⊓ ((i : ℕ) + u + 1) := by
    simp [ζ]
  have h_ne (i : Fin n) : β[i] < ζ[i] := by
    have : NeZero n := ⟨(Fin.pos i).ne'⟩
    exact LtToNat_Min_AddAdd.of.Lt0Sum (i := i) (h_sum i)
  have h_d : 0 < d := NeZero.pos d
  have hζn' (i : Fin n) : ζ[i] ≤ n := by
    simpa only [h_ζ i] using n.min_le_left ((i : ℕ) + u + 1)
  have hζle' (i : Fin n) : ζ[i] ≤ (i : ℕ) + u + 1 := by
    simpa only [h_ζ i] using n.min_le_right ((i : ℕ) + u + 1)
  have hbound1 : ∀ i : Fin n, (i.val : ℤ) < (β[i] : ℤ) + (l + 1) := by
    intro i
    have hle : ((i.val : ℤ) - l) ≤ (β[i] : ℤ) := by
      simpa only [h_β i] using le_sup_left
    omega
  have hbound2 : ∀ i : Fin n, ((β[i] : ℤ) - i.val + (l : ℤ)) % d = 0 := by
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
    have hsub : (β[i] : ℤ) - i.val + (l : ℤ) =
        ((i.val : ℤ) - l) ⊔ ((i.val : ℤ) - l) % d - ((i.val : ℤ) - l) := by
      rw [h_β i]
      ring
    rwa [hsub]
  have hbound3 : ∀ i : Fin n, ∀ j : ℕ, ((i.val : ℤ) < j + (l + 1)) →
      (((j : ℤ) - i.val + (l : ℤ)) % d = 0) → β[i] ≤ j := by
    intro i j hj hmod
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
        have := a.emod_nonneg (show (d : ℤ) ≠ 0 by omega)
        omega
      have hβi : (β[i] : ℤ) = a % d := by rw [hβa, max_eq_right hle]
      have hjeq : (j : ℤ) % d = a % d :=
        Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd (Int.dvd_of_emod_eq_zero hmod'))
      have hjd : (j : ℤ) % d ≤ (j : ℤ) := by
        obtain hlt | hge := lt_or_ge (j : ℤ) d
        ·
          rw [Int.emod_eq_of_lt (by positivity) hlt]
        ·
          have hd0 : (0 : ℤ) < (d : ℤ) := by exact_mod_cast h_d
          have := (j : ℤ).emod_lt_of_pos hd0
          omega
      have : (β[i] : ℤ) ≤ (j : ℤ) := by rwa [hβi, ← hjeq]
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
      have hβi : (β[i] : ℤ) = a := by rw [hβa, max_eq_left hle]
      have : (β[i] : ℤ) ≤ (j : ℤ) := by rwa [hβi]
      exact_mod_cast this
  have h_pos : 0 < ((𝟙[n, n] : ℝ ^ (n × n)).band_part l u d).sum₁ := by
    intro i
    have : NeZero n := ⟨(Fin.pos i).ne'⟩
    apply Lt0Sum.of.LtToNat_Min_AddAdd (i := i)
    simpa only [β, ζ, GetElem.fin] using h_ne i
  let M : ℝ ^ (n × n) :=
    A.exp.band_part l u d / (([i < n] A[i][β[i]:ζ[i]:d].exp.sum : Fin n → ℝ) :
      Fin 1 → Fin n → ℝ)ᵀ
  have hnew : ((A : ℝ* ^ (n × n)) + ((𝟙[n, n] : ℝ* ^ (n × n)).band_part l u d - (𝟙[n, n] : ℝ* ^ (n × n))) * ∞).softmax ≈
    (M : ℝ* ^ (n × n)) := by
    have hbr :
      ((A : ℝ* ^ (n × n)) + ((𝟙[n, n] : ℝ* ^ (n × n)).band_part l u d - (𝟙[n, n] : ℝ* ^ (n × n))) * ∞) =
        ((A : ℝ* ^ (n × n)) - ((𝟙[n, n] : ℝ* ^ (n × n)) - (𝟙[n, n] : ℝ* ^ (n × n)).band_part l u d) * ∞) := by
      ext i j
      change (A : ℝ* ^ (n × n)) i j + ((𝟙[n, n] : ℝ* ^ (n × n)).band_part l u d - (𝟙[n, n] : ℝ* ^ (n × n))) i j * ∞ =
        (A : ℝ* ^ (n × n)) i j - ((𝟙[n, n] : ℝ* ^ (n × n)) - (𝟙[n, n] : ℝ* ^ (n × n)).band_part l u d) i j * ∞
      simp only [Matrix.sub_apply, Matrix.of_apply, Nat.cast_one]
      ring
    rw [hbr]
    refine (XEqSoftmaxSub_Mul_InftyDiv_TStack_SumExpGet.Lt0Sum₁BandPartGet1 (h_pos := h_pos) A).trans
      (XEq.of.Eq ?_)
    ext i j
    simp only [Matrix.of_apply]
    congr 1
    simp only [M, ζ, GetElem.fin, HDiv.hDiv, Transpose.transpose, Function.transpose]
    have hβi : (β i : ℤ) = ((i : ℤ) - l) ⊔ ((i : ℤ) - l) % d := by
      simpa only [GetElem.fin] using h_β i
    rw [hβi]
  intro i a
  have h_βζ : β[i] ≤ ζ[i] := le_of_lt (h_ne i)
  have h_ζn : ζ[i] ≤ n := hζn' i
  have h_b1 := hbound1 i
  have h_b2 := hbound2 i
  have h_b3 : ∀ j : ℕ, ((i.val : ℤ) < j + (l + 1)) →
      (∀ _ : ((j : ℤ) - i.val + (l : ℤ)) % d = 0, β[i] ≤ j) := by
    intro j hj hmod
    exact hbound3 i j hj hmod
  have hmulcl : (((A : ℝ* ^ (n × n)) + ((𝟙[n, n] : ℝ* ^ (n × n)).band_part l u d - (𝟙[n, n] : ℝ* ^ (n × n))) * ∞).softmax * (V : ℝ* ^ (n × d_z))) i a ≈
    ↑((M * V) i a) := by
    let S : ℝ* ^ (n × n) :=
      (A : ℝ* ^ (n × n)) + ((𝟙[n, n] : ℝ* ^ (n × n)).band_part l u d - (𝟙[n, n] : ℝ* ^ (n × n))) * ∞
    have hnewS : S.softmax ≈ (M : ℝ* ^ (n × n)) := hnew
    have hleft :
      (((A : ℝ* ^ (n × n)) + ((𝟙[n, n] : ℝ* ^ (n × n)).band_part l u d - (𝟙[n, n] : ℝ* ^ (n × n))) * ∞).softmax * (V : ℝ* ^ (n × d_z))) i a =
        ∑ k : Fin n, S.softmax i k * (V k a : ℝ*) := by
      change (S.softmax * (V : ℝ* ^ (n × d_z))) i a = _
      rw [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro k _
      congr 1
    have hterm (k : Fin n) :
      S.softmax i k * (V k a : ℝ*) ≈ ↑(M i k * V k a) := by
      exact (XEqMulS.of.XEq.XEq.Imp_XEqInvS.Imp_XEqInvS
        (fun hinf => absurd hinf (NotInfinite (V k a)))
        (fun hinf => absurd hinf (NotInfinite (M i k)))
        (hnewS i k) (XEq.of.Eq rfl)).trans (XEq.of.Eq rfl)
    have hsumcl :
      (∑ k : Fin n, S.softmax i k * (V k a : ℝ*)) ≈
        ∑ k : Fin n, ↑(M i k * V k a) :=
      XEqSumS.of.All_XEq.OrAll_NotInfinite
        (Or.inl fun k => NotInfinite (M i k * V k a)) hterm
    have hsum_eq :
      (∑ k : Fin n, ((M i k * V k a : ℝ) : ℝ*)) = ((M * V) i a : ℝ*) := by
      rw [Matrix.mul_apply]
      exact (map_sum Hyperreal.coeRingHom.toRingHom
        (fun k : Fin n => M i k * V k a) Finset.univ).symm
    rw [hleft]
    exact hsumcl.trans (XEq.of.Eq hsum_eq)
  have hiff (k : Fin n) :
    decide (-(l : ℤ) ≤ (k : ℤ) - (i : ℤ) ∧
        (k : ℤ) - (i : ℤ) ≤ (u : ℤ) ∧
        (d : ℤ) ∣ (k : ℤ) - (i : ℤ) + (l : ℤ)) =
      decide ((i.val : ℤ) < (k.val : ℤ) + (l + 1) ∧
        (k.val : ℤ) < (i.val : ℤ) + (u + 1) ∧
        ((k.val : ℤ) - (i.val : ℤ) + (l : ℤ)) % d = 0) := by
    if hq : (i.val : ℤ) < (k.val : ℤ) + (l + 1) ∧
        (k.val : ℤ) < (i.val : ℤ) + (u + 1) ∧
        ((k.val : ℤ) - (i.val : ℤ) + (l : ℤ)) % d = 0 then
      rw [decide_eq_true hq,
        decide_eq_true (show -(l : ℤ) ≤ (k : ℤ) - (i : ℤ) ∧
          (k : ℤ) - (i : ℤ) ≤ (u : ℤ) ∧
          (d : ℤ) ∣ (k : ℤ) - (i : ℤ) + (l : ℤ) by
          exact ⟨by omega, by omega, Int.dvd_of_emod_eq_zero hq.2.2⟩)]
    else
      rw [decide_eq_false hq,
        decide_eq_false (fun hc => hq ⟨by omega, by omega,
          Int.dvd_iff_emod_eq_zero.mp hc.2.2⟩)]
  have hM_entry (k : Fin n) :
    M i k =
        if (k : ℤ) - (i : ℤ) ∈ Set.Icc (-(l : ℤ)) (u : ℤ) ∧
          (d : ℤ) ∣ (k : ℤ) - (i : ℤ) + (l : ℤ) then
          A[i][k].exp / A[i][β[i]:ζ[i]:d].exp.sum
        else 0 := by
    change (A.exp.band_part l u d / (([i < n] A[i][β[i]:ζ[i]:d].exp.sum : Fin n → ℝ) :
      Fin 1 → Fin n → ℝ)ᵀ) i k = _
    have hdiv :
      (A.exp.band_part l u d / (([i < n] A[i][β[i]:ζ[i]:d].exp.sum : Fin n → ℝ) :
        Fin 1 → Fin n → ℝ)ᵀ) i k =
        A.exp.band_part l u d i k / A[i][β[i]:ζ[i]:d].exp.sum := rfl
    rw [hdiv]
    simp only [BandPart.eq.Stack_IteAnd_And_Dvd_AddSub, Matrix.of_apply, Matrix.exp, Exp.exp, Set.mem_Icc]
    split_ifs <;> simp_all
  have hMf (k : Fin n) :
    M i k =
        if (i.val : ℤ) < (k.val : ℤ) + (l + 1) ∧
            (k.val : ℤ) < (i.val : ℤ) + (u + 1) ∧
            ((k.val : ℤ) - (i.val : ℤ) + (l : ℤ)) % d = 0 then
          A[i][k].exp / A[i][β[i]:ζ[i]:d].exp.sum
        else 0 := by
    have hprop :
      ((k : ℤ) - (i : ℤ) ∈ Set.Icc (-(l : ℤ)) (u : ℤ) ∧
          (d : ℤ) ∣ (k : ℤ) - (i : ℤ) + (l : ℤ)) ↔
        ((i.val : ℤ) < (k.val : ℤ) + (l + 1) ∧
          (k.val : ℤ) < (i.val : ℤ) + (u + 1) ∧
          ((k.val : ℤ) - (i.val : ℤ) + (l : ℤ)) % d = 0) := by
      simp only [Set.mem_Icc]
      constructor
      ·
        rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨by omega, by omega, Int.dvd_iff_emod_eq_zero.mp h3⟩
      ·
        rintro ⟨h1, h2, h3⟩
        exact ⟨⟨by omega, by omega⟩, Int.dvd_of_emod_eq_zero h3⟩
    rw [hM_entry k]
    if h : (i.val : ℤ) < (k.val : ℤ) + (l + 1) ∧
        (k.val : ℤ) < (i.val : ℤ) + (u + 1) ∧
        ((k.val : ℤ) - (i.val : ℤ) + (l : ℤ)) % d = 0 then
      rw [ite_eq_left (hprop.mpr h), ite_eq_left h]
    else
      have hb : ¬((k : ℤ) - (i : ℤ) ∈ Set.Icc (-(l : ℤ)) (u : ℤ) ∧
          (d : ℤ) ∣ (k : ℤ) - (i : ℤ) + (l : ℤ)) := fun hc => h (hprop.mp hc)
      rw [ite_eq_right hb, ite_eq_right h]
  let x := A[i][β[i]:ζ[i]:d]
  let Vs := V[β[i]:ζ[i]:d]
  have hvec : x.exp = A.exp[i][β[i]:ζ[i]:d] := by
    funext t
    simp [x, Function.exp, Function.getSliceFin, Matrix.exp, Exp.exp, Matrix.getElem_apply]
  have hxexp : A[i][β[i]:ζ[i]:d].exp.sum = A.exp[i][β[i]:ζ[i]:d].sum := by
    change x.exp.sum = _
    rw [hvec]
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
      h_b1 h_b2 h_b3 (h_ζ := by simp only [h_ζ i, Nat.add_assoc]) (g := fun k : Fin n => Real.exp (A i k) * V k a)
    simp only [GetElem.fin, Nat.add_sub_cancel] at hshift
    push_cast at hshift
    rw [hshift]
    simpa only [Matrix.exp, Exp.exp, Matrix.getElem_apply, GetElem.fin] using slice_sum h_βζ h_ζn (fun k => A.exp[i][k] * V k a)
  have hden :
    (∑ k : Fin n, if (i.val : ℤ) < (k.val : ℤ) + (l + 1) ∧
          (k.val : ℤ) < (i.val : ℤ) + (u + 1) ∧
          ((k.val : ℤ) - (i.val : ℤ) + (l : ℤ)) % d = 0 then Real.exp (A i k) else 0) =
      A[i][β[i]:ζ[i]:d].exp.sum := by
    rw [hxexp]
    rw [← Finset.sum_filter]
    have hshift := sum_filter_shift (i := i) (l := l + 1) (u := u + 1) (d := d) (β := β[i]) (ζ := ζ[i])
      h_b1 h_b2 h_b3 (h_ζ := by simp only [h_ζ i, Nat.add_assoc]) (g := fun k : Fin n => Real.exp (A i k))
    simp only [GetElem.fin, Nat.add_sub_cancel] at hshift
    push_cast at hshift
    rw [hshift]
    simpa only [Matrix.exp, Exp.exp, Matrix.getElem_apply, GetElem.fin] using slice_sum h_βζ h_ζn A.exp[i]
  have hMsum :
    (M * V) i a =
      (∑ k : Fin n, (if (i.val : ℤ) < (k.val : ℤ) + (l + 1) ∧
          (k.val : ℤ) < (i.val : ℤ) + (u + 1) ∧
          ((k.val : ℤ) - (i.val : ℤ) + (l : ℤ)) % d = 0 then Real.exp (A i k) else 0) * V k a) / A[i][β[i]:ζ[i]:d].exp.sum := by
    rw [Matrix.mul_apply, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    rw [hMf k]
    if h : (i.val : ℤ) < (k.val : ℤ) + (l + 1) ∧
        (k.val : ℤ) < (i.val : ℤ) + (u + 1) ∧
        ((k.val : ℤ) - (i.val : ℤ) + (l : ℤ)) % d = 0 then
      rw [ite_eq_left h, ite_eq_left h]
      rw [show A[i][k].exp = Real.exp (A i k) by simp [Matrix.getElem_apply]]
      exact div_mul_eq_mul_div₀ (Real.exp (A i k)) (V k a) A[i][β[i]:ζ[i]:d].exp.sum
    else
      rw [ite_eq_right h, ite_eq_right h]
      simp
  have hsoft : (x.softmax ᵥ* Vs) a = (x.exp ᵥ* Vs / x.exp.sum) a := by
    unfold Function.softmax
    simp only [Function.exp, Matrix.vecMul, dotProduct, Function.sum, finsum_eq_sum_of_fintype]
    change (∑ t, (Exp.exp (x t) / (∑ t, Exp.exp (x t))) * Vs t a) =
      ((∑ t, Exp.exp (x t) * Vs t a) / (∑ t, Exp.exp (x t)))
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun t _ => ?_
    exact div_mul_eq_mul_div₀ (Exp.exp (x t)) (Vs t a) (∑ t, Exp.exp (x t))
  have hfinal : (M * V) i a = (A[i][β[i]:ζ[i]:d].softmax ᵥ* V[β[i]:ζ[i]:d]) a := by
    rw [hMsum, hnum, hxexp]
    change (A.exp[i][β[i]:ζ[i]:d] ᵥ* Vs) a / A.exp[i][β[i]:ζ[i]:d].sum = (x.softmax ᵥ* Vs) a
    rw [hsoft, ← hvec]
    simp only [Vs, Function.sum, finsum_eq_sum_of_fintype, HDiv.hDiv]
  refine hmulcl.trans (XEq.of.Eq ?_)
  simp only [Matrix.of_apply, GetElem.fin] at hfinal ⊢
  rw [hfinal]
  exact congrArg (fun z : ℤ =>
    (↑((Function.softmax (Function.getSliceFin A[i] ⟨z, ↑(ζ i), ↑d⟩) ᵥ* Function.getSliceFin V ⟨z, ↑(ζ i), ↑d⟩) a) : ℝ*))
    (hβz i).symm


-- created on 2021-12-26
-- updated on 2027-01-01
