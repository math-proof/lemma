import Lemma.Matrix.XEqMulSoftmaxAdd_MulSub_1Infty_Stack_VecMulSoftmax_Get_Slice.Lt0Sum
import Instance.Coe.Int.Nat
import Instance.Coe.FunctionFin_Function.Matrix_Fin
import Instance.Data.Fin.Coe
import Instance.Dot.FunctionFin.FunctionFin_Function.FunctionFin
import Instance.Dot.Function_Matrix_Fin.Function_Matrix_Fin.Function_Matrix_Fin
import Instance.HAdd.Matrix_Fin.Function_Matrix_Fin.Function_Matrix_Fin
import Instance.Transpose.Function_Matrix_Fin.Function_Matrix_Fin
import Instance.GetElem.MatrixFin.Nat.Function.Fun_Lt
import Lemma.Matrix.All_EqLengthS.Lt0Sum₁BandPart_Sub_1
import Instance.Dot.FunctionFin.Matrix_Fin.FunctionFin
import Instance.CoeDep.FunctionFin_Function.Type.FunctionFin_Function
import Lemma.Matrix.CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq
import Lemma.List.LengthSlice.eq.Min
import Lemma.Matrix.Lt0Sum.is.LtToNat_Min_AddAdd
import Lemma.Nat.EqAdd_Mul_DivSub1Sign_2
import Lemma.Nat.Ceil.eq.DivAddSub_1
import Lemma.Nat.LtAdd_Mul.of.Lt_DivSubAddSub1.Gt_0
import Lemma.Vector.GetIndices.eq.AddToNatAdd_Mul_DivSub1Sign_2.of.Gt_0
import Lemma.Hyperreal.XEq.of.Eq
import Def.Order.Miscellaneous
import Mathlib.Data.Nat.Notation
import Def.Int.FinAddMul2_1.Nat
open Matrix (transpose)
open Hyperreal Vector List Nat Matrix Int
open scoped Transpose Matrix
attribute [local irreducible] Slice.length -- Use the row-count equality without unfolding both slice lengths during coercion.


/-- Dilated sliding-window attention uses the same strided slice for keys, values and relative position biases. -/
@[path]
private lemma direct_slice
  [NeZero (d : ℕ)] [NeZero (l : ℕ)] [NeZero (u : ℕ)]
  {n d_z : ℕ}
  {Q K V : ℝ ^ [n, d_z]}
  {K' V' : Fin n → ℝ ^ [n, d_z]}
-- given
  (h_sum : 0 < ((𝟙[n, n] : ℝ* ^ [n, n]).band_part (l - 1) (u - 1) d).sum₁) :
-- imply
  let β (i : Fin n) : ℤ := ((i : ℤ) - l + 1) ⊔ ((i : ℤ) - l + 1) % d
  let ζ (i : Fin n) : ℕ := n ⊓ ((i : ℕ) + u)
  ((((Q[:, _] ⬝ (Kᵀ + K'ᵀ))[:, 0] : ℝ* ^ [n, n]) + ((𝟙[n, n] : ℝ* ^ [n, n]).band_part (l - 1) (u - 1) d - (𝟙[n, n] : ℝ* ^ [n, n])) * ∞).softmax[:, _] ⬝ (V + V' : Fin n → ℝ* ^ [n, d_z]))[:, 0] ≈
    (↑([i < n] ((Q[i] ⬝ (K[β[i]:ζ[i]:d]ᵀ + K'[i][β[i]:ζ[i]:d]ᵀ)).softmax ⬝ (V[β[i]:ζ[i]:d] + V'[i][β[i]:ζ[i]:d]))) : ℝ* ^ [n, d_z]) := by
-- proof
  intro β ζ i s
  let A : ℝ ^ [n, n] := Matrix.of fun p q => ∑ t, Q p t * (K q t + K' p q t)
  have hl : ((l - 1 : ℕ) : ℤ) = (l : ℤ) - 1 := by
    rw [Nat.cast_sub (Nat.succ_le_of_lt (NeZero.pos l))]
    norm_num
  have hmain := XEqMulSoftmaxAdd_MulSub_1Infty_Stack_VecMulSoftmax_Get_Slice.Lt0Sum
    (n := n) (d_z := d_z) (l := l - 1) (u := u - 1) (d := d) (α := ℝ*) h_sum A
    (V + V'[i])
  refine (hmain i s).trans (XEq.of.Eq ?_)
  have harg : (i : ℤ) - ((l - 1 : ℕ) : ℤ) = (i : ℤ) - l + 1 := by
    rw [hl]
    ring
  have hβ : (((i : ℤ) - ((l - 1 : ℕ) : ℤ)) ⊔
    ((i : ℤ) - ((l - 1 : ℕ) : ℤ)) % (d : ℤ)) = β i := by
    simp only [β, harg]
  have hζ : n ⊓ ((i : ℕ) + (u - 1) + 1) = ζ i := by
    simp only [ζ, Nat.add_assoc, Nat.sub_add_cancel (Nat.succ_le_of_lt (NeZero.pos u))]
  simp only [Matrix.of_apply, GetElem.fin]
  let f (p : ℤ × ℤ) : ℝ :=
    ((Function.softmax (Function.getSliceFin (A i) ⟨p.1, p.2, (d : ℤ)⟩) ⬝ Function.getSliceFin (V + V'[i]) ⟨p.1, p.2, (d : ℤ)⟩) s)
  have hp : (((i : ℤ) - ((l - 1 : ℕ) : ℤ)) ⊔
    ((i : ℤ) - ((l - 1 : ℕ) : ℤ)) % (d : ℤ),
    ((n ⊓ ((i : ℕ) + (u - 1) + 1) : ℕ) : ℤ)) = (β i, (ζ i : ℤ)) := by
    exact Prod.ext hβ (congrArg (fun k : ℕ => (k : ℤ)) hζ)
  apply congrArg Hyperreal.ofReal
  show f ((((i : ℤ) - ((l - 1 : ℕ) : ℤ)) ⊔
    ((i : ℤ) - ((l - 1 : ℕ) : ℤ)) % (d : ℤ)),
    ((n ⊓ ((i : ℕ) + (u - 1) + 1) : ℕ) : ℤ)) = f (β i, (ζ i : ℤ))
  exact congrArg f hp

@[path]
private lemma slice_reindex_apply
  [NeZero (d : ℕ)] [NeZero (l : ℕ)] [NeZero (u : ℕ)]
  {n d_z z : ℕ}
  {F : Fin n → ℝ ^ [n, d_z]}
  {b : ℤ}
-- given
  (h_b : b ≥ 0)
  (h_len : Slice.length (⟨0, (z : ℤ) - b, (d : ℤ)⟩ : Slice) (n ⊓ (l + u - 1)) =
    Slice.length (⟨b, (z : ℤ), (d : ℤ)⟩ : Slice) n)
  (i : Fin n) (r : Fin (Slice.length ⟨b, (z : ℤ), (d : ℤ)⟩ n)) (a : Fin d_z) :
-- imply
  let F'' : ℝ ^ [n ⊓ (l + u - 1), d_z] :=
    Matrix.of fun (j : Fin (n ⊓ (l + u - 1))) (t : Fin d_z) =>
      F[i] ⟨(n - 1) ⊓ ((j : ℕ) + b.toNat), by omega⟩ t
  (Matrix.reindex (finCongr h_len) (Equiv.refl (Fin d_z))
      (Matrix.of (Function.getSliceFin F'' ⟨0, (z : ℤ) - b, (d : ℤ)⟩))) r a =
    Function.getSliceFin F[i] ⟨b, (z : ℤ), (d : ℤ)⟩ r a := by
-- proof
  intro F''
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
    Function.getSliceFin, Equiv.refl_symm, Equiv.refl_apply]
  dsimp only [F'', Matrix.of_apply]
  have hd : 0 < d := NeZero.pos d
  set j' : Fin (Slice.length (⟨0, (z : ℤ) - b, (d : ℤ)⟩ : Slice) (n ⊓ (l + u - 1))) :=
    (finCongr h_len).symm r with hj'def
  have hj'val : (j' : ℕ) = (r : ℕ) := by
    simp [hj'def, finCongr_symm, finCongr_apply, Fin.val_cast]
  have h_idx0 : (Slice.indices (⟨0, (z : ℤ) - b, (d : ℤ)⟩ : Slice)
      (n ⊓ (l + u - 1)) j' : ℕ) = d * (j' : ℕ) := by
    have h := GetIndices.eq.AddToNatAdd_Mul_DivSub1Sign_2.of.Gt_0.fun
      (a := (0 : ℤ)) (b := (z : ℤ) - b) (N := n ⊓ (l + u - 1)) (d := d) hd j'
    have hA0 : (Slice.Add_Mul_DivSub1Sign_2 (n ⊓ (l + u - 1)) (0 : ℤ)).toNat = 0 := by
      have h0 : Slice.Add_Mul_DivSub1Sign_2 (n ⊓ (l + u - 1)) (0 : ℤ) = ((0 : ℕ) : ℤ) := by
        rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, Nat.EqAdd_Mul_DivSub1Sign_2]
      rw [h0, Int.toNat_natCast]
    rw [hA0, Nat.zero_add] at h
    exact_mod_cast h
  have h_idxβ : (Slice.indices (⟨b, (z : ℤ), (d : ℤ)⟩ : Slice) n r : ℕ) =
      b.toNat + d * (r : ℕ) := by
    have h := GetIndices.eq.AddToNatAdd_Mul_DivSub1Sign_2.of.Gt_0.fun
      (a := b) (b := (z : ℤ)) (N := n) (d := d) hd r
    have hstart : Slice.Add_Mul_DivSub1Sign_2 n b = (b.toNat : ℤ) := by
      have hb : (b.toNat : ℤ) = b := Int.toNat_of_nonneg h_b
      rw [← hb]
      exact Nat.EqAdd_Mul_DivSub1Sign_2 n b.toNat
    rw [hstart, Int.toNat_natCast] at h
    exact_mod_cast h
  have hq_lt : b.toNat + d * (r : ℕ) < n := by
    rw [← h_idxβ]
    exact (Slice.indices (⟨b, (z : ℤ), (d : ℤ)⟩ : Slice) n r).isLt
  refine congrArg (fun z' : Fin n => F[i] z' a) ?_
  apply Fin.ext
  change (n - 1) ⊓ ((Slice.indices (⟨0, (z : ℤ) - b, (d : ℤ)⟩ : Slice)
    (n ⊓ (l + u - 1)) j' : ℕ) + b.toNat) =
    (Slice.indices (⟨b, (z : ℤ), (d : ℤ)⟩ : Slice) n r : ℕ)
  rw [h_idx0, hj'val]
  have hmin : (n - 1) ⊓ (d * (r : ℕ) + b.toNat) = b.toNat + d * (r : ℕ) := by
    have hle : d * (r : ℕ) + b.toNat ≤ n - 1 := by omega
    rw [Nat.min_eq_right hle]
    omega
  rw [hmin, ← h_idxβ]

/--
Dilated sliding-window attention with relative position bias, written without the usual
`1 / √d_z` score scaling: by convention `√d_z` is absorbed into `Q`. For each query row `i`,
with `β[i] = (i - l + 1) ⊔ ((i - l + 1) mod d)` and `ζ[i] = n ⊓ (i + u)`, the masked
attention output equals the stacked per-row softmax over the dilated slice
`K[β[i]:ζ[i]:d] + K''[i][0:ζ[i]-β[i]:d]` attending to
`V[β[i]:ζ[i]:d] + V''[i][0:ζ[i]-β[i]:d]`, where `K''` and `V''` reindex `K'` and `V'` by
`j ↦ (n - 1) ⊓ (j + β[i])` on the window of length `n ⊓ (l + u - 1)`.

Self-Attention with Relative Position Representations
(https://arxiv.org/abs/1803.02155)
-/
@[path]
private lemma main
  [NeZero (d : ℕ)] [NeZero (l : ℕ)] [NeZero (u : ℕ)]
  {n d_z : ℕ}
  {Q K V : ℝ ^ [n, d_z]}
  {K' V' : Fin n → ℝ ^ [n, d_z]}
-- given
  (h_sum : 0 < ((𝟙[n, n] : ℝ* ^ [n, n]).band_part (l - 1) (u - 1) d).sum₁) :
-- imply
  let β (i : Fin n) : ℤ := ((i : ℤ) - l + 1) ⊔ ((i : ℤ) - l + 1) % d
  let ζ (i : Fin n) : ℕ := n ⊓ ((i : ℕ) + u)
  let K'' (i : Fin n) : ℝ ^ [n ⊓ (l + u - 1), d_z] :=
    [j < (n ⊓ (l + u - 1))]
      K'[i][(n - 1) ⊓ ((j : ℕ) + (β[i] : ℕ))]
  let V'' (i : Fin n) : ℝ ^ [n ⊓ (l + u - 1), d_z] :=
    [j < (n ⊓ (l + u - 1))]
      V'[i][(n - 1) ⊓ ((j : ℕ) + (β[i] : ℕ))]
  have := All_EqLengthS.Lt0Sum₁BandPart_Sub_1 (d := d) (l := l) (u := u) h_sum
  letI := fun i : Fin n => Fact.mk (this i)
  ((((Q[:, _] ⬝ (Kᵀ + K'ᵀ))[:, 0] : ℝ* ^ [n, n]) + ((𝟙[n, n] : ℝ* ^ [n, n]).band_part (l - 1) (u - 1) d - (𝟙[n, n] : ℝ* ^ [n, n])) * ∞).softmax[:, _] ⬝ (V + V' : Fin n → ℝ* ^ [n, d_z]))[:, 0] ≈
    (↑([i < n]
      ((Q[i] ⬝
        (K[β[i]:ζ[i]:d]ᵀ + (K''[i][0:ζ[i]-β[i]:d] : Fin (Slice.length ⟨β[i], ζ[i], d⟩ n) → Fin d_z → ℝ)ᵀ)).softmax ⬝
        (V[β[i]:ζ[i]:d] + (V''[i][0:ζ[i]-β[i]:d] : Fin (Slice.length ⟨β[i], ζ[i], d⟩ n) → Fin d_z → ℝ)))) : ℝ* ^ [n, d_z]) := by
-- proof
  intro β ζ K'' V'' hlen i s
  have hu := Matrix.XEqGetDotGetSoftmaxAddGetDot_AddTS_Slice0MulSubBandPart_Sub_1.Lt0Sum₁BandPart_Sub_1.direct_slice
    (d := d) (l := l) (u := u) (n := n) (d_z := d_z) (Q := Q) (K := K) (V := V) (K' := K') (V' := V') h_sum
  refine (hu i s).trans (XEq.of.Eq ?_)
  simp only [Matrix.of_apply, GetElem.fin]
  apply congrArg Hyperreal.ofReal
  have hβ0all : ∀ j : Fin n, β j ≥ 0 := by
    intro j
    have : β j = ((j : ℤ) - l + 1) ⊔ ((j : ℤ) - l + 1) % (d : ℤ) := rfl
    rw [this]
    exact (Int.emod_nonneg _ (by exact_mod_cast NeZero.ne d)).trans (le_max_right _ _)
  let := Fact.mk (hlen i)
  have hKmat : (K''[i][0:ζ[i]-β[i]:d] : Fin (Slice.length ⟨β[i], ζ[i], d⟩ n) → Fin d_z → ℝ) = K'[i][β[i]:ζ[i]:d] := by
    funext r a
    have h := slice_reindex_apply (F := K') (b := β[i]) (z := ζ i) (h_b := hβ0all i) (h_len := hlen i) i r a
    dsimp only at h
    rwa [← CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq] at h
  have hVmat :
    (Matrix.of (Function.getSliceFin V ⟨β[i], (ζ i : ℤ), (d : ℤ)⟩) + Matrix.reindex (finCongr (hlen i)) (Equiv.refl (Fin d_z))
      (Matrix.of (Function.getSliceFin (V'' i) ⟨0, (ζ i : ℤ) - β[i], (d : ℤ)⟩))) =
    Matrix.of (Function.getSliceFin V ⟨β[i], (ζ i : ℤ), (d : ℤ)⟩ + Function.getSliceFin V'[i] ⟨β[i], (ζ i : ℤ), (d : ℤ)⟩) := by
    ext r a
    have hV'' : (Matrix.reindex (finCongr (hlen i)) (Equiv.refl (Fin d_z))
          (Matrix.of (Function.getSliceFin (V'' i) ⟨0, (ζ i : ℤ) - β[i], (d : ℤ)⟩))) r a =
        Function.getSliceFin V'[i] ⟨β[i], (ζ i : ℤ), (d : ℤ)⟩ r a := by
      exact slice_reindex_apply (F := V') (b := β[i]) (z := ζ i) (h_b := hβ0all i) (h_len := hlen i) i r a
    simp only [Matrix.add_apply, Matrix.of_apply, Pi.add_apply]
    rw [hV'']
  rw [← CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq] at hVmat
  erw [hKmat, hVmat]
  simp only [β, ζ, GetElem.fin]
  rfl

set_option maxHeartbeats 999999

private lemma ceil_div_eq
  [NeZero (d : ℕ)]
  {a b : ℕ}
-- given
  (h_b : b ≤ a) :
-- imply
  ⌈((a : ℚ) - b) / d⌉ = (((a - b + d - 1) / d : ℕ) : ℤ) := by
-- proof
  have h_d : d > 0 := NeZero.pos d
  have h_cast : ((a : ℚ) - b) / d = ((a - b : ℕ) : ℚ) / d := by
    rw [← Nat.cast_sub h_b]
  rw [h_cast, Ceil.eq.DivAddSub_1]
  have h_num : (d : ℤ) - 1 + (a - b : ℕ) = ((a - b + d - 1 : ℕ) : ℤ) := by
    omega
  rw [h_num, Int.ofNat_ediv_ofNat]

private lemma ceil_div_nat_eq
  [NeZero (d : ℕ)]
-- given
  (a : ℕ) :
-- imply
  (⌈(a : ℚ) / d⌉ : ℕ) = (a + d - 1) / d := by
-- proof
  have h := ceil_div_eq (d := d) (a := a) (b := 0) (Nat.zero_le a)
  simp only [Nat.cast_zero, sub_zero, Nat.sub_zero] at h
  rw [h, Int.toNat_natCast]

private lemma compact_prefix_length
  [NeZero (d : ℕ)]
  {n m ζ b : ℕ}
-- given
  (h_b : b ≤ ζ)
  (h_n : ζ ≤ n)
  (h_w : ζ - b ≤ m) :
-- imply
  Slice.length (⟨0, ⌈((ζ : ℚ) - b) / d⌉, 1⟩ : Slice) ((m + d - 1) / d) =
    Slice.length (⟨(b : ℤ), (ζ : ℤ), (d : ℤ)⟩ : Slice) n := by
-- proof
  have h_d : d > 0 := NeZero.pos d
  have h_c : (ζ - b + d - 1) / d ≤ (m + d - 1) / d :=
    Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right h_w _) _)
  rw [ceil_div_eq h_b, LengthSlice.eq.Min, Nat.min_eq_left h_c]
  unfold Slice.length
  dsimp only
  rw [EqAdd_Mul_DivSub1Sign_2 n b, EqAdd_Mul_DivSub1Sign_2 n ζ]
  simp only [Int.toNat_natCast, Nat.min_eq_left h_n]
  rw [← Nat.cast_sub (R := ℚ) h_b, Ceil.eq.DivAddSub_1]
  have h_num : (d : ℤ) - 1 + (ζ - b : ℕ) = ((ζ - b + d - 1 : ℕ) : ℤ) := by
    omega
  rw [h_num]
  have h_div : (((ζ - b + d - 1 : ℕ) : ℤ) / d) = (((ζ - b + d - 1) / d : ℕ) : ℤ) :=
    Int.ofNat_ediv_ofNat
  rw [h_div, Int.toNat_natCast]

private lemma window_facts
  [NeZero (d : ℕ)] [NeZero (l : ℕ)] [NeZero (u : ℕ)]
  {n : ℕ}
  {β : Fin n → ℤ}
  {ζ : Fin n → ℕ}
-- given
  (h_sum : 0 < ((𝟙[n, n] : ℝ* ^ [n, n]).band_part (l - 1) (u - 1) d).sum₁)
  (h_β : ∀ i : Fin n, β[i] = ((i : ℤ) - l + 1) ⊔ ((i : ℤ) - l + 1) % d)
  (h_ζ : ∀ i : Fin n, ζ[i] = n ⊓ ((i : ℕ) + u))
  (i : Fin n) :
-- imply
  β[i] ≥ 0 ∧ β[i].toNat < ζ[i] ∧ ζ[i] ≤ n ∧ ζ[i] - β[i].toNat ≤ n ⊓ (l + u - 1) := by
-- proof
  have : NeZero n := ⟨i.pos.ne'⟩
  have h_β0 : β[i] ≥ 0 := by
    rw [h_β]
    exact (Int.emod_nonneg _ (by exact_mod_cast NeZero.ne d)).trans (le_max_right _ _)
  have h_lt := LtToNat_Min_AddAdd.of.Lt0Sum (α := ℝ*) (m := n) (n := n) (l := l - 1) (u := u - 1) (d := d) (i := i) (h_sum i)
  have h_l : ((l - 1 : ℕ) : ℤ) = (l : ℤ) - 1 := by
    rw [Nat.cast_sub (Nat.succ_le_of_lt (NeZero.pos l))]
    norm_num
  have h_βeq : (((i : ℤ) - ((l - 1 : ℕ) : ℤ)) ⊔ ((i : ℤ) - ((l - 1 : ℕ) : ℤ)) % d).toNat = β[i].toNat := by
    rw [h_β, h_l]
    ring_nf
  have h_ζeq : n ⊓ ((i : ℕ) + (u - 1) + 1) = ζ[i] := by
    rw [h_ζ, Nat.add_assoc, Nat.sub_add_cancel (Nat.succ_le_of_lt (NeZero.pos u))]
  have h_βζ : β[i].toNat < ζ[i] := by
    rwa [← h_βeq, ← h_ζeq]
  have h_n : ζ[i] ≤ n := by
    rw [h_ζ]
    apply inf_le_left
  refine ⟨h_β0, h_βζ, h_n, ?_⟩
  have h_ge : ((i : ℤ) - l + 1) ≤ β[i] := by
    rw [h_β]
    exact le_max_left _ _
  have h_le : (ζ[i] : ℤ) ≤ (i : ℤ) + u := by
    rw [h_ζ]
    exact_mod_cast inf_le_right
  have h_b : β[i].toNat ≤ ζ[i] := Nat.le_of_lt h_βζ
  have h_coe : (β[i].toNat : ℤ) = β[i] := Int.toNat_of_nonneg h_β0
  exact le_inf (Nat.sub_le_of_le_add (by omega)) (by omega)

private lemma compact_len
  [NeZero (d : ℕ)] [NeZero (l : ℕ)] [NeZero (u : ℕ)]
  {n : ℕ}
  {β : Fin n → ℤ}
  {ζ : Fin n → ℕ}
-- given
  (h_sum : 0 < ((𝟙[n, n] : ℝ* ^ [n, n]).band_part (l - 1) (u - 1) d).sum₁)
  (h_β : ∀ i : Fin n, β[i] = ((i : ℤ) - l + 1) ⊔ ((i : ℤ) - l + 1) % d)
  (h_ζ : ∀ i : Fin n, ζ[i] = n ⊓ ((i : ℕ) + u))
  (i : Fin n) :
-- imply
  Slice.length (⟨0, ⌈((ζ[i] : ℚ) - β[i]) / d⌉, 1⟩ : Slice) (⌈((n ⊓ (l + u - 1) : ℕ) : ℚ) / d⌉ : ℕ) =
    Slice.length (⟨β[i], (ζ[i] : ℤ), (d : ℤ)⟩ : Slice) n := by
-- proof
  obtain ⟨h_β0, h_βζ, h_n, h_w⟩ := window_facts h_sum h_β h_ζ i
  have h_len0 := compact_prefix_length (d := d) (n := n) (m := n ⊓ (l + u - 1)) (ζ := ζ[i]) (b := β[i].toNat) (Nat.le_of_lt h_βζ) h_n h_w
  have h_βz : β[i] = (β[i].toNat : ℤ) := (Int.toNat_of_nonneg h_β0).symm
  have h_βq : (β[i] : ℚ) = (β[i].toNat : ℚ) := by
    exact_mod_cast h_βz
  rwa [ceil_div_nat_eq, h_βq, h_βz]

private lemma clipped_slice_eq
  [NeZero (d : ℕ)] [NeZero (l : ℕ)] [NeZero (u : ℕ)]
  {n d_z k : ℕ}
  {w : ℝ ^ [2 * k + 1, d_z]}
  {β : Fin n → ℤ}
  {ζ : Fin n → ℕ}
  {i : Fin n}
-- given
  (h_b : β[i] ≥ 0)
  (h_len : Slice.length (⟨0, (ζ[i] : ℤ) - β[i], (d : ℤ)⟩ : Slice) (n ⊓ (l + u - 1)) =
    Slice.length (⟨β[i], (ζ[i] : ℤ), (d : ℤ)⟩ : Slice) n) :
-- imply
  let K'' : ℝ ^ [n ⊓ (l + u - 1), d_z] :=
    [j < (n ⊓ (l + u - 1))]
      w[(((k : ℤ) + clip ((j : ℤ) - i + β[i]) (-k) k : ℤ) : ℕ)]'((clipped_index k ((j : ℤ) - i + β[i])).isLt)
  let K' : ℝ ^ [n, d_z] :=
    [j < n]
      w[(((k : ℤ) + clip ((j : ℤ) - i) (-k) k : ℤ) : ℕ)]'((clipped_index k ((j : ℤ) - i)).isLt)
  cast (congrArg (fun m => Fin m → Fin d_z → ℝ) h_len)
      (Function.getSliceFin K'' ⟨0, (ζ[i] : ℤ) - β[i], (d : ℤ)⟩) =
    Function.getSliceFin K' ⟨β[i], (ζ[i] : ℤ), (d : ℤ)⟩ := by
-- proof
  intro K'' K'
  funext r a
  have hd : 0 < d := NeZero.pos d
  have h_cast := CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq h_len
    (Matrix.of (Function.getSliceFin K'' ⟨0, (ζ[i] : ℤ) - β[i], (d : ℤ)⟩))
  change (cast (congrArg (fun m => Fin m → Fin d_z → ℝ) h_len)
    (Function.getSliceFin K'' ⟨0, (ζ[i] : ℤ) - β[i], (d : ℤ)⟩)) r a =
    Function.getSliceFin K' ⟨β[i], (ζ[i] : ℤ), (d : ℤ)⟩ r a
  rw [show (cast (congrArg (fun m => Fin m → Fin d_z → ℝ) h_len)
      (Function.getSliceFin K'' ⟨0, (ζ[i] : ℤ) - β[i], (d : ℤ)⟩) : Fin _ → Fin d_z → ℝ) =
    Matrix.reindex (finCongr h_len) (Equiv.refl _) (Matrix.of (Function.getSliceFin K'' ⟨0, (ζ[i] : ℤ) - β[i], (d : ℤ)⟩)) from h_cast]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
    Equiv.refl_symm, Equiv.refl_apply, Function.getSliceFin]
  set j' : Fin (Slice.length (⟨0, (ζ[i] : ℤ) - β[i], (d : ℤ)⟩ : Slice) (n ⊓ (l + u - 1))) :=
    (finCongr h_len).symm r with hj'def
  have hj'val : (j' : ℕ) = (r : ℕ) := by
    simp [hj'def, finCongr_symm, finCongr_apply, Fin.val_cast]
  have h_idx0 : (Slice.indices (⟨0, (ζ[i] : ℤ) - β[i], (d : ℤ)⟩ : Slice)
      (n ⊓ (l + u - 1)) j' : ℕ) = d * (j' : ℕ) := by
    have h := GetIndices.eq.AddToNatAdd_Mul_DivSub1Sign_2.of.Gt_0.fun
      (a := (0 : ℤ)) (b := (ζ[i] : ℤ) - β[i]) (N := n ⊓ (l + u - 1)) (d := d) hd j'
    have hA0 : (Slice.Add_Mul_DivSub1Sign_2 (n ⊓ (l + u - 1)) (0 : ℤ)).toNat = 0 := by
      have h0 : Slice.Add_Mul_DivSub1Sign_2 (n ⊓ (l + u - 1)) (0 : ℤ) = ((0 : ℕ) : ℤ) := by
        rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, Nat.EqAdd_Mul_DivSub1Sign_2]
      rw [h0, Int.toNat_natCast]
    rw [hA0, Nat.zero_add] at h
    exact_mod_cast h
  have h_idxβ : (Slice.indices (⟨β[i], (ζ[i] : ℤ), (d : ℤ)⟩ : Slice) n r : ℕ) =
      β[i].toNat + d * (r : ℕ) := by
    have h := GetIndices.eq.AddToNatAdd_Mul_DivSub1Sign_2.of.Gt_0.fun
      (a := β[i]) (b := (ζ[i] : ℤ)) (N := n) (d := d) hd r
    have hstart : Slice.Add_Mul_DivSub1Sign_2 n β[i] = (β[i].toNat : ℤ) := by
      have hb : (β[i].toNat : ℤ) = β[i] := Int.toNat_of_nonneg h_b
      rw [← hb]
      exact n.EqAdd_Mul_DivSub1Sign_2 β[i].toNat
    rw [hstart, Int.toNat_natCast] at h
    exact_mod_cast h
  have h_arg : ((Slice.indices (⟨0, (ζ[i] : ℤ) - β[i], (d : ℤ)⟩ : Slice)
      (n ⊓ (l + u - 1)) j' : ℤ) - i + β[i]) =
      ((Slice.indices (⟨β[i], (ζ[i] : ℤ), (d : ℤ)⟩ : Slice) n r : ℕ) : ℤ) - i := by
    rw [show (Slice.indices (⟨0, (ζ[i] : ℤ) - β[i], (d : ℤ)⟩ : Slice)
        (n ⊓ (l + u - 1)) j' : ℤ) = (d * (j' : ℕ) : ℕ) by exact_mod_cast h_idx0]
    rw [show (Slice.indices (⟨β[i], (ζ[i] : ℤ), (d : ℤ)⟩ : Slice) n r : ℕ) = β[i].toNat + d * (r : ℕ) from h_idxβ]
    have hβ : (β[i].toNat : ℤ) = β[i] := Int.toNat_of_nonneg h_b
    rw [hj'val]
    omega
  dsimp only [K'', K', Matrix.of_apply]
  rw [h_arg]

private lemma shift_len
  [NeZero (d : ℕ)] [NeZero (l : ℕ)] [NeZero (u : ℕ)]
  {n : ℕ}
  {β : Fin n → ℤ}
  {ζ : Fin n → ℕ}
-- given
  (h_sum : 0 < ((𝟙[n, n] : ℝ* ^ [n, n]).band_part (l - 1) (u - 1) d).sum₁)
  (h_β : ∀ i : Fin n, β[i] = ((i : ℤ) - l + 1) ⊔ ((i : ℤ) - l + 1) % d)
  (h_ζ : ∀ i : Fin n, ζ[i] = n ⊓ ((i : ℕ) + u))
  (i : Fin n) :
-- imply
  Slice.length (⟨0, (ζ[i] : ℤ) - β[i], (d : ℤ)⟩ : Slice) (n ⊓ (l + u - 1)) =
    Slice.length (⟨β[i], (ζ[i] : ℤ), (d : ℤ)⟩ : Slice) n := by
-- proof
  obtain ⟨h_β0, h_βζ, h_n, h_w⟩ := window_facts h_sum h_β h_ζ i
  have h_βz : β[i] = (β[i].toNat : ℤ) := (Int.toNat_of_nonneg h_β0).symm
  have h_b : β[i].toNat ≤ ζ[i] := Nat.le_of_lt h_βζ
  have h_stop : (ζ[i] : ℤ) - β[i] = ((ζ[i] - β[i].toNat : ℕ) : ℤ) := by
    rw [h_βz]
    exact (Nat.cast_sub h_b).symm
  have h_βn : β[i] = (β[i].toNat : ℤ) := h_βz
  unfold Slice.length
  rw [h_stop, h_βn]
  dsimp only
  have h_0 : Slice.Add_Mul_DivSub1Sign_2 (n ⊓ (l + u - 1)) (0 : ℤ) = ((0 : ℕ) : ℤ) := by
    rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, EqAdd_Mul_DivSub1Sign_2]
  rw [h_0]
  simp only [EqAdd_Mul_DivSub1Sign_2, Int.toNat_natCast]
  simp only [Nat.min_eq_left h_w, Nat.min_eq_left h_n]
  rw [Nat.cast_sub h_b]
  simp

private lemma compact_entry
  [NeZero (d : ℕ)] [NeZero (l : ℕ)] [NeZero (u : ℕ)]
  {n d_z k r : ℕ}
  {K' : Fin n → ℝ ^ [n, d_z]}
  {β : Fin n → ℤ}
  {ζ : Fin n → ℕ}
  {w : ℝ ^ [2 * k + 1, d_z]}
  {K'' : Fin n → ℝ ^ [(⌈((n ⊓ (l + u - 1) : ℕ) : ℚ) / d⌉ : ℕ), d_z]}
  {i : Fin n}
-- given
  (h_sum : 0 < ((𝟙[n, n] : ℝ* ^ [n, n]).band_part (l - 1) (u - 1) d).sum₁)
  (h_β : ∀ i : Fin n, β[i] = ((i : ℤ) - l + 1) ⊔ ((i : ℤ) - l + 1) % d)
  (h_ζ : ∀ i : Fin n, ζ[i] = n ⊓ ((i : ℕ) + u))
  (h_K : ∀ (i : Fin n) (j : Fin n) (t : Fin d_z), K'[i][j][t] = (w[(((k : ℤ) + clip ((j : ℤ) - i) (-k) k : ℤ) : ℕ)]'((clipped_index k ((j : ℤ) - i)).isLt))[t])
  (h_K' : ∀ (i : Fin n) (m : Fin (⌈((n ⊓ (l + u - 1) : ℕ) : ℚ) / d⌉ : ℕ)) (t : Fin d_z), K''[i][m][t] = (w[(((k : ℤ) + clip ((m : ℤ) * d + β[i] - i) (-k) k : ℤ) : ℕ)]'((clipped_index k ((m : ℤ) * d + β[i] - i)).isLt))[t])
  (h_r : r < Slice.length ⟨β[i], (ζ[i] : ℤ), (d : ℤ)⟩ n)
  (h_c : r < (⌈((n ⊓ (l + u - 1) : ℕ) : ℚ) / d⌉ : ℕ))
  (h_dr : d * r < n ⊓ (l + u - 1))
  (a : Fin d_z) :
-- imply
  K''[i][(⟨r, h_c⟩ : Fin (⌈((n ⊓ (l + u - 1) : ℕ) : ℚ) / d⌉ : ℕ))][a] =
    ([j < (n ⊓ (l + u - 1))]
      K'[i][(n - 1) ⊓ ((j : ℕ) + (β[i] : ℕ))])[(⟨d * r, h_dr⟩ : Fin (n ⊓ (l + u - 1)))][a] := by
-- proof
  let c : ℕ := (ζ[i] - β[i].toNat + d - 1) / d
  let K_nc : ℝ ^ [n ⊓ (l + u - 1), d_z] :=
    [j < (n ⊓ (l + u - 1))]
      K'[i][(n - 1) ⊓ ((j : ℕ) + (β[i] : ℕ))]
  have h_len := compact_len (d := d) (l := l) (u := u) h_sum h_β h_ζ i
  have h_shift := shift_len (d := d) (l := l) (u := u) h_sum h_β h_ζ i
  change K''[i][(⟨r, h_c⟩ : Fin (⌈((n ⊓ (l + u - 1) : ℕ) : ℚ) / d⌉ : ℕ))][a] =
    K_nc[(⟨d * r, h_dr⟩ : Fin (n ⊓ (l + u - 1)))][a]
  obtain ⟨h_β0, h_βζ, h_n, h_w⟩ := window_facts h_sum h_β h_ζ i
  have h_d : d > 0 := NeZero.pos d
  have h_βz : β[i] = (β[i].toNat : ℤ) := (Int.toNat_of_nonneg h_β0).symm
  have h_βq : (β[i] : ℚ) = (β[i].toNat : ℚ) := by
    exact_mod_cast h_βz
  have h_ceil : ⌈((ζ[i] : ℚ) - β[i]) / d⌉ = (c : ℤ) := by
    rw [h_βq, ceil_div_eq (Nat.le_of_lt h_βζ)]
  have h_len_c := h_len
  rw [h_ceil] at h_len_c
  have h_le_c : c ≤ (⌈((n ⊓ (l + u - 1) : ℕ) : ℚ) / d⌉ : ℕ) := by
    rw [ceil_div_nat_eq]
    exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right h_w _) _)
  have h_pref : Slice.length (⟨0, (c : ℤ), 1⟩ : Slice) (⌈((n ⊓ (l + u - 1) : ℕ) : ℚ) / d⌉ : ℕ) = c := by
    rw [LengthSlice.eq.Min, Nat.min_eq_left h_le_c]
  have h_rc : r < c := by
    rwa [← h_len_c, h_pref] at h_r
  have h_nβ : β[i].toNat + r * d < ζ[i] :=
    LtAdd_Mul.of.Lt_DivSubAddSub1.Gt_0 h_d h_rc
  have h_idx : β[i].toNat + r * d < n :=
    lt_of_lt_of_le h_nβ h_n
  have h_n0 : n > 0 := i.pos
  simp only [K_nc]
  have h_pred : d * r + β[i].toNat ≤ n - 1 := by
    have h_comm : β[i].toNat + r * d < n := h_idx
    rw [Nat.add_comm, Nat.mul_comm] at h_comm
    exact Nat.le_pred_of_lt h_comm
  have h_min : (n - 1) ⊓ (d * r + β[i].toNat) = β[i].toNat + r * d := by
    rw [Nat.min_eq_right h_pred, Nat.add_comm, Nat.mul_comm]
  have h_j : (n - 1) ⊓ (d * r + (β[i] : ℕ)) < n := by
    have h_eq : (β[i] : ℕ) = β[i].toNat := rfl
    rw [h_eq]
    exact lt_of_le_of_lt (Nat.min_le_right _ _) (lt_of_le_of_lt h_pred (Nat.pred_lt h_n0.ne'))
  have h_clip :
    clipped_index k (((⟨(n - 1) ⊓ (d * r + (β[i] : ℕ)), h_j⟩ : Fin n) : ℤ) - i) =
      clipped_index k ((r : ℤ) * d + β[i] - i) := by
    apply congrArg (clipped_index k)
    have h_coe : (β[i].toNat : ℤ) = β[i] := Int.toNat_of_nonneg h_β0
    simp only [h_min]
    push_cast
    rw [h_coe]
    ring_nf
  rw [h_K' i (⟨r, h_c⟩ : Fin _) a]
  change w[clipped_index k ((r : ℤ) * d + β[i] - i)][a] =
    K'[i][(⟨(n - 1) ⊓ (d * r + (β[i] : ℕ)), h_j⟩ : Fin n)][a]
  rw [h_K i (⟨(n - 1) ⊓ (d * r + (β[i] : ℕ)), h_j⟩ : Fin n) a]
  change w[clipped_index k ((r : ℤ) * d + β[i] - i)][a] =
    w[clipped_index k (((⟨(n - 1) ⊓ (d * r + (β[i] : ℕ)), h_j⟩ : Fin n) : ℤ) - i)][a]
  rw [h_clip]

private lemma prefix_indices
  {n l u d : ℕ}
  {β : Fin n → ℤ}
  {ζ : Fin n → ℕ}
  {i : Fin n}
-- given
  (h_len : Slice.length (⟨0, ⌈((ζ[i] : ℚ) - β[i]) / d⌉, 1⟩ : Slice) (⌈((n ⊓ (l + u - 1) : ℕ) : ℚ) / d⌉ : ℕ) =
    Slice.length (⟨β[i], (ζ[i] : ℤ), (d : ℤ)⟩ : Slice) n)
  (r : Fin (Slice.length (⟨β[i], (ζ[i] : ℤ), (d : ℤ)⟩ : Slice) n)) :
-- imply
  (Slice.indices (⟨0, ⌈((ζ[i] : ℚ) - β[i]) / d⌉, 1⟩ : Slice) (⌈((n ⊓ (l + u - 1) : ℕ) : ℚ) / d⌉ : ℕ) ((finCongr h_len).symm r) : ℕ) = r := by
-- proof
  have h := GetIndices.eq.AddToNatAdd_Mul_DivSub1Sign_2.of.Gt_0.fun (a := (0 : ℤ)) (b := ⌈((ζ[i] : ℚ) - β[i]) / d⌉) (N := (⌈((n ⊓ (l + u - 1) : ℕ) : ℚ) / d⌉ : ℕ)) (d := 1) (by decide) ((finCongr h_len).symm r)
  have h_A0 : (Slice.Add_Mul_DivSub1Sign_2 (⌈((n ⊓ (l + u - 1) : ℕ) : ℚ) / d⌉ : ℕ) (0 : ℤ)).toNat = 0 := by
    have h_0 : Slice.Add_Mul_DivSub1Sign_2 (⌈((n ⊓ (l + u - 1) : ℕ) : ℚ) / d⌉ : ℕ) (0 : ℤ) = ((0 : ℕ) : ℤ) := by
      rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, EqAdd_Mul_DivSub1Sign_2]
    rw [h_0, Int.toNat_natCast]
  have h_r' : ((finCongr h_len).symm r : ℕ) = r := by
    simp [finCongr_symm, finCongr_apply, Fin.val_cast]
  rw [h_A0, Nat.zero_add, Nat.one_mul, h_r'] at h
  exact_mod_cast h

private lemma shift_indices
  [NeZero (d : ℕ)]
  {n l u : ℕ}
  {β : Fin n → ℤ}
  {ζ : Fin n → ℕ}
  {i : Fin n}
-- given
  (h_shift : Slice.length (⟨0, (ζ[i] : ℤ) - β[i], (d : ℤ)⟩ : Slice) (n ⊓ (l + u - 1)) =
    Slice.length (⟨β[i], (ζ[i] : ℤ), (d : ℤ)⟩ : Slice) n)
  (r : Fin (Slice.length (⟨β[i], (ζ[i] : ℤ), (d : ℤ)⟩ : Slice) n)) :
-- imply
  (Slice.indices (⟨0, (ζ[i] : ℤ) - β[i], (d : ℤ)⟩ : Slice) (n ⊓ (l + u - 1)) ((finCongr h_shift).symm r) : ℕ) = d * r := by
-- proof
  have h := GetIndices.eq.AddToNatAdd_Mul_DivSub1Sign_2.of.Gt_0.fun (a := (0 : ℤ)) (b := (ζ[i] : ℤ) - β[i]) (N := n ⊓ (l + u - 1)) (d := d) (NeZero.pos d) ((finCongr h_shift).symm r)
  have h_A0 : (Slice.Add_Mul_DivSub1Sign_2 (n ⊓ (l + u - 1)) (0 : ℤ)).toNat = 0 := by
    have h_0 : Slice.Add_Mul_DivSub1Sign_2 (n ⊓ (l + u - 1)) (0 : ℤ) = ((0 : ℕ) : ℤ) := by
      rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, EqAdd_Mul_DivSub1Sign_2]
    rw [h_0, Int.toNat_natCast]
  have h_r' : ((finCongr h_shift).symm r : ℕ) = r := by
    simp [finCongr_symm, finCongr_apply, Fin.val_cast]
  rw [h_A0, Nat.zero_add, h_r'] at h
  exact_mod_cast h

private lemma cast_slice_shift
  {N L d_z : ℕ}
  {f g : Fin N → Fin d_z → ℝ}
  {a b d : ℤ}
-- given
  (h_a : Slice.length (⟨0, a, d⟩ : Slice) N = L)
  (h_b : Slice.length (⟨0, b, d⟩ : Slice) N = L)
  (h_fun : f = g)
  (h_idx : ∀ r : Fin L,
    (Slice.indices (⟨0, a, d⟩ : Slice) N ((finCongr h_a).symm r)) =
      (Slice.indices (⟨0, b, d⟩ : Slice) N ((finCongr h_b).symm r))) :
-- imply
  (cast (congrArg (fun m => Fin m → Fin d_z → ℝ) h_a) (f.getSliceFin ⟨0, a, d⟩) : Fin L → Fin d_z → ℝ) =
    (cast (congrArg (fun m => Fin m → Fin d_z → ℝ) h_b) (g.getSliceFin ⟨0, b, d⟩) : Fin L → Fin d_z → ℝ) := by
-- proof
  funext r a'
  have h_castL := CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq h_a (Matrix.of (f.getSliceFin ⟨0, a, d⟩))
  have h_castR := CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq h_b (Matrix.of (g.getSliceFin ⟨0, b, d⟩))
  change (cast (congrArg (fun m => Fin m → Fin d_z → ℝ) h_a) (f.getSliceFin ⟨0, a, d⟩)) r a' =
    (cast (congrArg (fun m => Fin m → Fin d_z → ℝ) h_b) (g.getSliceFin ⟨0, b, d⟩)) r a'
  rw [show (cast (congrArg (fun m => Fin m → Fin d_z → ℝ) h_a) (f.getSliceFin ⟨0, a, d⟩) : Fin _ → Fin d_z → ℝ) =
    Matrix.reindex (finCongr h_a) (Equiv.refl _) (Matrix.of (f.getSliceFin ⟨0, a, d⟩)) from h_castL]
  rw [show (cast (congrArg (fun m => Fin m → Fin d_z → ℝ) h_b) (g.getSliceFin ⟨0, b, d⟩) : Fin _ → Fin d_z → ℝ) =
    Matrix.reindex (finCongr h_b) (Equiv.refl _) (Matrix.of (g.getSliceFin ⟨0, b, d⟩)) from h_castR]
  rw [h_fun]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, Equiv.refl_symm, Equiv.refl_apply, Function.getSliceFin]
  rw [h_idx r]

private lemma compact_slice
  [NeZero (d : ℕ)] [NeZero (l : ℕ)] [NeZero (u : ℕ)]
  {n d_z k : ℕ}
  {A' : Fin n → ℝ ^ [n, d_z]}
  {β : Fin n → ℤ}
  {ζ : Fin n → ℕ}
  {w : ℝ ^ [2 * k + 1, d_z]}
  {A'' : Fin n → ℝ ^ [(⌈((n ⊓ (l + u - 1) : ℕ) : ℚ) / d⌉ : ℕ), d_z]}
  {i : Fin n}
-- given
  (h_sum : 0 < ((𝟙[n, n] : ℝ* ^ [n, n]).band_part (l - 1) (u - 1) d).sum₁)
  (h_β : ∀ i : Fin n, β[i] = ((i : ℤ) - l + 1) ⊔ ((i : ℤ) - l + 1) % d)
  (h_ζ : ∀ i : Fin n, ζ[i] = n ⊓ ((i : ℕ) + u))
  (h_A : ∀ (i : Fin n) (j : Fin n) (t : Fin d_z), A'[i][j][t] = (w[(((k : ℤ) + clip ((j : ℤ) - i) (-k) k : ℤ) : ℕ)]'((clipped_index k ((j : ℤ) - i)).isLt))[t])
  (h_A' : ∀ (i : Fin n) (m : Fin (⌈((n ⊓ (l + u - 1) : ℕ) : ℚ) / d⌉ : ℕ)) (t : Fin d_z), A''[i][m][t] = (w[(((k : ℤ) + clip ((m : ℤ) * d + β[i] - i) (-k) k : ℤ) : ℕ)]'((clipped_index k ((m : ℤ) * d + β[i] - i)).isLt))[t]) :
-- imply
  cast (congrArg (fun m => Fin m → Fin d_z → ℝ)
      (compact_len (d := d) (l := l) (u := u) (n := n) h_sum h_β h_ζ i))
    (Function.getSliceFin A''[i] ⟨0, ⌈((ζ[i] : ℚ) - β[i]) / d⌉, 1⟩) =
  cast (congrArg (fun m => Fin m → Fin d_z → ℝ)
      (shift_len (d := d) (l := l) (u := u) (n := n) h_sum h_β h_ζ i))
    (Function.getSliceFin (Matrix.of fun j : Fin (n ⊓ (l + u - 1)) =>
      A'[i][(n - 1) ⊓ ((j : ℕ) + (β[i] : ℕ))]) ⟨0, (ζ[i] : ℤ) - β[i], (d : ℤ)⟩) := by
-- proof
  let A_nc : ℝ ^ [n ⊓ (l + u - 1), d_z] :=
    [j < (n ⊓ (l + u - 1))]
      A'[i][(n - 1) ⊓ ((j : ℕ) + (β[i] : ℕ))]
  have h_leni := compact_len (d := d) (l := l) (u := u) h_sum h_β h_ζ i
  have h_shifti := shift_len (d := d) (l := l) (u := u) h_sum h_β h_ζ i
  change (cast (congrArg (fun m => Fin m → Fin d_z → ℝ) h_leni) (Function.getSliceFin A''[i] ⟨0, ⌈((ζ[i] : ℚ) - β[i]) / d⌉, 1⟩)) =
    (cast (congrArg (fun m => Fin m → Fin d_z → ℝ) h_shifti) (Function.getSliceFin A_nc ⟨0, (ζ[i] : ℤ) - β[i], (d : ℤ)⟩))
  funext r a
  have h_castL := CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq h_leni (Matrix.of (Function.getSliceFin A''[i] ⟨0, ⌈((ζ[i] : ℚ) - β[i]) / d⌉, 1⟩))
  have h_castR := CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq h_shifti (Matrix.of (Function.getSliceFin A_nc ⟨0, (ζ[i] : ℤ) - β[i], (d : ℤ)⟩))
  change (cast (congrArg (fun m => Fin m → Fin d_z → ℝ) h_leni) (Function.getSliceFin A''[i] ⟨0, ⌈((ζ[i] : ℚ) - β[i]) / d⌉, 1⟩)) r a =
    (cast (congrArg (fun m => Fin m → Fin d_z → ℝ) h_shifti) (Function.getSliceFin A_nc ⟨0, (ζ[i] : ℤ) - β[i], (d : ℤ)⟩)) r a
  rw [show (cast (congrArg (fun m => Fin m → Fin d_z → ℝ) h_leni) (Function.getSliceFin A''[i] ⟨0, ⌈((ζ[i] : ℚ) - β[i]) / d⌉, 1⟩) : Fin _ → Fin d_z → ℝ) =
    Matrix.reindex (finCongr h_leni) (Equiv.refl _) (Matrix.of (Function.getSliceFin A''[i] ⟨0, ⌈((ζ[i] : ℚ) - β[i]) / d⌉, 1⟩)) from h_castL]
  rw [show (cast (congrArg (fun m => Fin m → Fin d_z → ℝ) h_shifti) (Function.getSliceFin A_nc ⟨0, (ζ[i] : ℤ) - β[i], (d : ℤ)⟩) : Fin _ → Fin d_z → ℝ) =
    Matrix.reindex (finCongr h_shifti) (Equiv.refl _) (Matrix.of (Function.getSliceFin A_nc ⟨0, (ζ[i] : ℤ) - β[i], (d : ℤ)⟩)) from h_castR]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, Equiv.refl_symm, Equiv.refl_apply, Function.getSliceFin]
  have h_pref := prefix_indices (l := l) (u := u) h_leni
  have h_nc := shift_indices (l := l) (u := u) h_shifti
  have h_c : (r : ℕ) < (⌈((n ⊓ (l + u - 1) : ℕ) : ℚ) / d⌉ : ℕ) := by
    have h_lt := (Slice.indices (⟨0, ⌈((ζ[i] : ℚ) - β[i]) / d⌉, 1⟩ : Slice) (⌈((n ⊓ (l + u - 1) : ℕ) : ℚ) / d⌉ : ℕ) ((finCongr h_leni).symm r)).isLt
    rwa [h_pref r] at h_lt
  have h_dr : d * (r : ℕ) < n ⊓ (l + u - 1) := by
    have h_lt := (Slice.indices (⟨0, (ζ[i] : ℤ) - β[i], (d : ℤ)⟩ : Slice) (n ⊓ (l + u - 1)) ((finCongr h_shifti).symm r)).isLt
    rwa [h_nc r] at h_lt
  have h_entry := compact_entry h_sum h_β h_ζ h_A h_A' r.isLt h_c h_dr a
  have h_idxL :
    (Slice.indices (⟨0, ⌈((ζ[i] : ℚ) - β[i]) / d⌉, 1⟩ : Slice) (⌈((n ⊓ (l + u - 1) : ℕ) : ℚ) / d⌉ : ℕ) ((finCongr h_leni).symm r)) =
      (⟨r, h_c⟩ : Fin (⌈((n ⊓ (l + u - 1) : ℕ) : ℚ) / d⌉ : ℕ)) :=
    Fin.ext (h_pref r)
  have h_idxR :
    (Slice.indices (⟨0, (ζ[i] : ℤ) - β[i], (d : ℤ)⟩ : Slice) (n ⊓ (l + u - 1)) ((finCongr h_shifti).symm r)) =
      (⟨d * (r : ℕ), h_dr⟩ : Fin (n ⊓ (l + u - 1))) :=
    Fin.ext (h_nc r)
  rwa [h_idxL, h_idxR]

/--
Dilated sliding-window attention with compact relative-position tables.
The usual `1 / √d_z` score scaling is omitted: `√d_z` is absorbed into `Q`,
matching [the dilated Matrix lemma](?lemma=Matrix.XEqGetDotGetSoftmaxAddGetDot_AddTS_Slice0MulSubBandPart_Sub_1.Lt0Sum₁BandPart_Sub_1).
For each query row, the masked softmax attends over the dilated key slice plus
the compact relative-position prefix of the same length.

Self-Attention with Relative Position Representations
(https://arxiv.org/abs/1803.02155)
-/
@[path]
private lemma ceiling
  [NeZero (d : ℕ)] [NeZero (l : ℕ)] [NeZero (u : ℕ)]
  {n d_z k : ℕ}
  {Q K V : ℝ ^ [n, d_z]}
  {«w^K» «w^V» : ℝ ^ [2 * k + 1, d_z]}
-- given
  (h_sum : 0 < ((𝟙[n, n] : ℝ* ^ [n, n]).band_part (l - 1) (u - 1) d).sum₁) :
-- imply
  let β (i : Fin n) : ℤ := ((i : ℤ) - l + 1) ⊔ ((i : ℤ) - l + 1) % d
  let ζ (i : Fin n) : ℕ := n ⊓ ((i : ℕ) + u)
  let K' (i : Fin n) : ℝ ^ [n, d_z] :=
    [j < n]
      «w^K»[(((k : ℤ) + clip ((j : ℤ) - i) (-k) k : ℤ) : ℕ)]'((clipped_index k ((j : ℤ) - i)).isLt)
  let V' (i : Fin n) : ℝ ^ [n, d_z] :=
    [j < n]
      «w^V»[(((k : ℤ) + clip ((j : ℤ) - i) (-k) k : ℤ) : ℕ)]'((clipped_index k ((j : ℤ) - i)).isLt)
  let K'' (i : Fin n) : ℝ ^ [(⌈((n ⊓ (l + u - 1) : ℕ) : ℚ) / d⌉ : ℕ), d_z] :=
    [j < (⌈((n ⊓ (l + u - 1) : ℕ) : ℚ) / d⌉ : ℕ)]
      «w^K»[(((k : ℤ) + clip ((j : ℤ) * d + β[i] - i) (-k) k : ℤ) : ℕ)]'((clipped_index k ((j : ℤ) * d + β[i] - i)).isLt)
  let V'' (i : Fin n) : ℝ ^ [(⌈((n ⊓ (l + u - 1) : ℕ) : ℚ) / d⌉ : ℕ), d_z] :=
    [j < (⌈((n ⊓ (l + u - 1) : ℕ) : ℚ) / d⌉ : ℕ)]
      «w^V»[(((k : ℤ) + clip ((j : ℤ) * d + β[i] - i) (-k) k : ℤ) : ℕ)]'((clipped_index k ((j : ℤ) * d + β[i] - i)).isLt)
  have := compact_len (d := d) (l := l) (u := u) (n := n) (β := β) (ζ := ζ) h_sum (fun _ => rfl) (fun _ => rfl)
  letI := fun i : Fin n => Fact.mk (this i)
  ((((Q[:, _] ⬝ (Kᵀ + K'ᵀ))[:, 0] : ℝ* ^ [n, n]) + ((𝟙[n, n] : ℝ* ^ [n, n]).band_part (l - 1) (u - 1) d - (𝟙[n, n] : ℝ* ^ [n, n])) * ∞).softmax[:, _] ⬝ (V + V' : Fin n → ℝ* ^ [n, d_z]))[:, 0] ≈
    (↑([i < n]
      ((Q[i] ⬝
        (K[β[i]:ζ[i]:d]ᵀ + (K''[i][:⌈((ζ[i] : ℚ) - β[i]) / d⌉] : Fin (Slice.length ⟨β[i], ζ[i], d⟩ n) → Fin d_z → ℝ)ᵀ)).softmax ⬝
        (V[β[i]:ζ[i]:d] + (V''[i][:⌈((ζ[i] : ℚ) - β[i]) / d⌉] : Fin (Slice.length ⟨β[i], ζ[i], d⟩ n) → Fin d_z → ℝ)))) : ℝ* ^ [n, d_z]) := by
-- proof
  intro β ζ K' V' K'' V'' h_len i s
  have h_β : ∀ i : Fin n, β[i] = ((i : ℤ) - l + 1) ⊔ ((i : ℤ) - l + 1) % d := fun _ => rfl
  have h_ζ : ∀ i : Fin n, ζ[i] = n ⊓ ((i : ℕ) + u) := fun _ => rfl
  have h_K' : ∀ (i : Fin n) (m : Fin (⌈((n ⊓ (l + u - 1) : ℕ) : ℚ) / d⌉ : ℕ)) (t : Fin d_z), K''[i][m][t] = «w^K»[clipped_index k ((m : ℤ) * d + β[i] - i)][t] :=
    fun _ _ _ => rfl
  have h_V' : ∀ (i : Fin n) (m : Fin (⌈((n ⊓ (l + u - 1) : ℕ) : ℚ) / d⌉ : ℕ)) (t : Fin d_z), V''[i][m][t] = «w^V»[clipped_index k ((m : ℤ) * d + β[i] - i)][t] :=
    fun _ _ _ => rfl
  have h_M := main (d := d) (l := l) (u := u) (n := n) (d_z := d_z) (Q := Q) (K := K) (V := V) (K' := K') (V' := V') h_sum
  refine (h_M i s).trans (XEq.of.Eq ?_)
  simp only [Matrix.of_apply, GetElem.fin]
  apply congrArg Hyperreal.ofReal
  have h_βi : ((i : ℤ) - l + 1) ⊔ ((i : ℤ) - l + 1) % d = β[i] := (h_β i).symm
  have h_ζi : n ⊓ ((i : ℕ) + u) = ζ[i] := (h_ζ i).symm
  have h_βto : (((i : ℤ) - l + 1) ⊔ ((i : ℤ) - l + 1) % d).toNat = β[i].toNat := by
    rw [h_βi]
  let K_nc : ℝ ^ [n ⊓ (l + u - 1), d_z] :=
    [j < (n ⊓ (l + u - 1))]
      K'[i][(n - 1) ⊓ ((j : ℕ) + (β[i] : ℕ))]
  let V_nc : ℝ ^ [n ⊓ (l + u - 1), d_z] :=
    [j < (n ⊓ (l + u - 1))]
      V'[i][(n - 1) ⊓ ((j : ℕ) + (β[i] : ℕ))]
  have h_leni := h_len i
  have h_shifti := shift_len (d := d) (l := l) (u := u) h_sum h_β h_ζ i
  let := Fact.mk h_leni
  let := Fact.mk h_shifti
  have h_slice :
    (⟨((i : ℤ) - l + 1) ⊔ ((i : ℤ) - l + 1) % d, ((n ⊓ ((i : ℕ) + u) : ℕ) : ℤ), (d : ℤ)⟩ : Slice) =
      ⟨β[i], (ζ[i] : ℤ), (d : ℤ)⟩ :=
    congrArg₂ (fun a b => (⟨a, b, (d : ℤ)⟩ : Slice)) h_βi (congrArg (fun z : ℕ => (z : ℤ)) h_ζi)
  have h_lenM :
    Slice.length (⟨((i : ℤ) - l + 1) ⊔ ((i : ℤ) - l + 1) % d, ((n ⊓ ((i : ℕ) + u) : ℕ) : ℤ), (d : ℤ)⟩ : Slice) n =
      Slice.length (⟨β[i], (ζ[i] : ℤ), (d : ℤ)⟩ : Slice) n :=
    congrArg (fun s : Slice => s.length n) h_slice
  have h_nat : (((i : ℤ) - l + 1) ⊔ ((i : ℤ) - l + 1) % d).toNat = β[i].toNat := h_βto
  have h_Knc :
    ([j < (n ⊓ (l + u - 1))] K'[i][(n - 1) ⊓ ((j : ℕ) + (((i : ℤ) - l + 1) ⊔ ((i : ℤ) - l + 1) % d).toNat)] : ℝ ^ [n ⊓ (l + u - 1), d_z]) = K_nc := by
    ext j t
    simp only [K_nc, Matrix.of_apply, h_nat]
  have h_Vnc :
    ([j < (n ⊓ (l + u - 1))] V'[i][(n - 1) ⊓ ((j : ℕ) + (((i : ℤ) - l + 1) ⊔ ((i : ℤ) - l + 1) % d).toNat)] : ℝ ^ [n ⊓ (l + u - 1), d_z]) = V_nc := by
    ext j t
    simp only [V_nc, Matrix.of_apply, h_nat]
  have h_nc := shift_indices (l := l) (u := u) h_shifti
  have h_Kslice :
    (K''[i][:⌈((ζ[i] : ℚ) - β[i]) / d⌉] : Fin (Slice.length ⟨β[i], ζ[i], d⟩ n) → Fin d_z → ℝ) =
      (K_nc[0:ζ[i] - β[i]:d] : Fin (Slice.length ⟨β[i], ζ[i], d⟩ n) → Fin d_z → ℝ) := by
    simpa only [K_nc] using compact_slice (β := β) (ζ := ζ) (k := k) h_sum h_β h_ζ (fun _ _ _ => rfl) h_K'
  have h_Vslice :
    (V''[i][:⌈((ζ[i] : ℚ) - β[i]) / d⌉] : Fin (Slice.length ⟨β[i], ζ[i], d⟩ n) → Fin d_z → ℝ) =
      (V_nc[0:ζ[i] - β[i]:d] : Fin (Slice.length ⟨β[i], ζ[i], d⟩ n) → Fin d_z → ℝ) := by
    simpa only [V_nc] using compact_slice (β := β) (ζ := ζ) (k := k) h_sum h_β h_ζ (fun _ _ _ => rfl) h_V'
  have h_shiftM :
    Slice.length (⟨0, ((n ⊓ ((i : ℕ) + u) : ℕ) : ℤ) - ((i : ℤ) - l + 1) ⊔ ((i : ℤ) - l + 1) % d, (d : ℤ)⟩ : Slice) (n ⊓ (l + u - 1)) =
      Slice.length (⟨β[i], (ζ[i] : ℤ), (d : ℤ)⟩ : Slice) n := by
    have h_stop : ((n ⊓ ((i : ℕ) + u) : ℕ) : ℤ) - ((i : ℤ) - l + 1) ⊔ ((i : ℤ) - l + 1) % d = (ζ[i] : ℤ) - β[i] := by
      rw [h_βi, h_ζi]
    rwa [h_stop]
  have h_idxM (r : Fin (Slice.length ⟨β[i], (ζ[i] : ℤ), (d : ℤ)⟩ n)) :
    (Slice.indices (⟨0, ((n ⊓ ((i : ℕ) + u) : ℕ) : ℤ) - ((i : ℤ) - l + 1) ⊔ ((i : ℤ) - l + 1) % d, (d : ℤ)⟩ : Slice) (n ⊓ (l + u - 1)) ((finCongr h_shiftM).symm r)) =
      (Slice.indices (⟨0, (ζ[i] : ℤ) - β[i], (d : ℤ)⟩ : Slice) (n ⊓ (l + u - 1)) ((finCongr h_shifti).symm r)) := by
    apply Fin.ext
    have h := GetIndices.eq.AddToNatAdd_Mul_DivSub1Sign_2.of.Gt_0.fun (a := (0 : ℤ)) (b := ((n ⊓ ((i : ℕ) + u) : ℕ) : ℤ) - ((i : ℤ) - l + 1) ⊔ ((i : ℤ) - l + 1) % d) (N := n ⊓ (l + u - 1)) (d := d) (NeZero.pos d) ((finCongr h_shiftM).symm r)
    have h_A0 : (Slice.Add_Mul_DivSub1Sign_2 (n ⊓ (l + u - 1)) (0 : ℤ)).toNat = 0 := by
      have h_0 : Slice.Add_Mul_DivSub1Sign_2 (n ⊓ (l + u - 1)) (0 : ℤ) = ((0 : ℕ) : ℤ) := by
        rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, EqAdd_Mul_DivSub1Sign_2]
      rw [h_0, Int.toNat_natCast]
    have h_r' : ((finCongr h_shiftM).symm r : ℕ) = r := by
      simp [finCongr_symm, finCongr_apply, Fin.val_cast]
    rw [h_A0, Nat.zero_add, h_r'] at h
    exact h.trans (h_nc r).symm
  let := Fact.mk h_lenM
  let := Fact.mk h_shiftM
  have h_KMnc :
    (cast (congrArg (fun m => Fin m → Fin d_z → ℝ) h_shiftM) (Function.getSliceFin ([j < (n ⊓ (l + u - 1))] K'[i][(n - 1) ⊓ ((j : ℕ) + (((i : ℤ) - l + 1) ⊔ ((i : ℤ) - l + 1) % d).toNat)]) ⟨0, ((n ⊓ ((i : ℕ) + u) : ℕ) : ℤ) - ((i : ℤ) - l + 1) ⊔ ((i : ℤ) - l + 1) % d, (d : ℤ)⟩) : Fin (Slice.length ⟨β[i], ζ[i], d⟩ n) → Fin d_z → ℝ) =
      (K_nc[0:ζ[i] - β[i]:d] : Fin (Slice.length ⟨β[i], ζ[i], d⟩ n) → Fin d_z → ℝ) := by
    have h_fun :
      (fun j : Fin (n ⊓ (l + u - 1)) => K'[i][(n - 1) ⊓ ((j : ℕ) + (((i : ℤ) - l + 1) ⊔ ((i : ℤ) - l + 1) % d).toNat)]) =
        (K_nc : Fin (n ⊓ (l + u - 1)) → Fin d_z → ℝ) := by
      funext j t
      exact congrFun (congrFun h_Knc j) t
    exact cast_slice_shift (N := n ⊓ (l + u - 1)) (L := Slice.length ⟨β[i], (ζ[i] : ℤ), (d : ℤ)⟩ n)
      (f := fun j : Fin (n ⊓ (l + u - 1)) => K'[i][(n - 1) ⊓ ((j : ℕ) + (((i : ℤ) - l + 1) ⊔ ((i : ℤ) - l + 1) % d).toNat)])
      (g := K_nc) (a := ((n ⊓ ((i : ℕ) + u) : ℕ) : ℤ) - ((i : ℤ) - l + 1) ⊔ ((i : ℤ) - l + 1) % d)
      (b := (ζ[i] : ℤ) - β[i]) (d := (d : ℤ)) h_shiftM h_shifti h_fun (fun r => h_idxM r)
  have h_VMnc :
    (cast (congrArg (fun m => Fin m → Fin d_z → ℝ) h_shiftM) (Function.getSliceFin ([j < (n ⊓ (l + u - 1))] V'[i][(n - 1) ⊓ ((j : ℕ) + (((i : ℤ) - l + 1) ⊔ ((i : ℤ) - l + 1) % d).toNat)]) ⟨0, ((n ⊓ ((i : ℕ) + u) : ℕ) : ℤ) - ((i : ℤ) - l + 1) ⊔ ((i : ℤ) - l + 1) % d, (d : ℤ)⟩) : Fin (Slice.length ⟨β[i], ζ[i], d⟩ n) → Fin d_z → ℝ) =
      (V_nc[0:ζ[i] - β[i]:d] : Fin (Slice.length ⟨β[i], ζ[i], d⟩ n) → Fin d_z → ℝ) := by
    have h_fun :
      (fun j : Fin (n ⊓ (l + u - 1)) => V'[i][(n - 1) ⊓ ((j : ℕ) + (((i : ℤ) - l + 1) ⊔ ((i : ℤ) - l + 1) % d).toNat)]) =
        (V_nc : Fin (n ⊓ (l + u - 1)) → Fin d_z → ℝ) := by
      funext j t
      exact congrFun (congrFun h_Vnc j) t
    exact cast_slice_shift (N := n ⊓ (l + u - 1)) (L := Slice.length ⟨β[i], (ζ[i] : ℤ), (d : ℤ)⟩ n)
      (f := fun j : Fin (n ⊓ (l + u - 1)) => V'[i][(n - 1) ⊓ ((j : ℕ) + (((i : ℤ) - l + 1) ⊔ ((i : ℤ) - l + 1) % d).toNat)])
      (g := V_nc) (a := ((n ⊓ ((i : ℕ) + u) : ℕ) : ℤ) - ((i : ℤ) - l + 1) ⊔ ((i : ℤ) - l + 1) % d)
      (b := (ζ[i] : ℤ) - β[i]) (d := (d : ℤ)) h_shiftM h_shifti h_fun (fun r => h_idxM r)
  erw [h_KMnc, h_VMnc, ← h_Kslice, ← h_Vslice]
  simp [β, ζ]

/--
Dilated sliding-window attention with relative position bias, written without the usual
`1 / √d_z` score scaling: by convention `√d_z` is absorbed into `Q`. For each query row `i`,
the masked attention output equals the stacked per-row softmax over the dilated slice
`K[β[i]:ζ[i]:d] + K''[i][0:ζ[i]-β[i]:d]` attending to
`V[β[i]:ζ[i]:d] + V''[i][0:ζ[i]-β[i]:d]`, where `K''` and `V''` reindex `K'` and `V'` by
`j ↦ (n - 1) ⊓ (j + β[i])` on the window of length `n ⊓ (l + u - 1)`.
-/
@[path]
private lemma stepped_slice
  [NeZero (d : ℕ)]
  [NeZero (l : ℕ)]
  [NeZero (u : ℕ)]
  {n d_z k : ℕ}
  {Q K V : ℝ ^ [n, d_z]}
  {«w^K» «w^V» : ℝ ^ [2 * k + 1, d_z]}
-- given
  (h_sum : 0 < ((𝟙[n, n] : ℝ* ^ [n, n]).band_part (l - 1) (u - 1) d).sum₁) :
-- imply
  let β (i : Fin n) : ℤ := ((i : ℤ) - l + 1) ⊔ ((i : ℤ) - l + 1) % d
  let ζ (i : Fin n) : ℕ := n ⊓ ((i : ℕ) + u)
  let K' (i : Fin n) : ℝ ^ [n, d_z] :=
    [j < n]
      «w^K»[(((k : ℤ) + clip ((j : ℤ) - i) (-k) k : ℤ) : ℕ)]'((clipped_index k ((j : ℤ) - i)).isLt)
  let V' (i : Fin n) : ℝ ^ [n, d_z] :=
    [j < n]
      «w^V»[(((k : ℤ) + clip ((j : ℤ) - i) (-k) k : ℤ) : ℕ)]'((clipped_index k ((j : ℤ) - i)).isLt)
  let K'' (i : Fin n) : ℝ ^ [n ⊓ (l + u - 1), d_z] :=
    [j < (n ⊓ (l + u - 1))]
      «w^K»[(((k : ℤ) + clip ((j : ℤ) - i + β[i]) (-k) k : ℤ) : ℕ)]'((clipped_index k ((j : ℤ) - i + β[i])).isLt)
  let V'' (i : Fin n) : ℝ ^ [n ⊓ (l + u - 1), d_z] :=
    [j < (n ⊓ (l + u - 1))]
      «w^V»[(((k : ℤ) + clip ((j : ℤ) - i + β[i]) (-k) k : ℤ) : ℕ)]'((clipped_index k ((j : ℤ) - i + β[i])).isLt)
  have := All_EqLengthS.Lt0Sum₁BandPart_Sub_1 (d := d) (l := l) (u := u) h_sum
  letI := fun i : Fin n => Fact.mk (this i)
  ((((Q[:, _] ⬝ (Kᵀ + K'ᵀ))[:, 0] : ℝ* ^ [n, n]) + ((𝟙[n, n] : ℝ* ^ [n, n]).band_part (l - 1) (u - 1) d - (𝟙[n, n] : ℝ* ^ [n, n])) * ∞).softmax[:, _] ⬝ (V + V' : Fin n → ℝ* ^ [n, d_z]))[:, 0] ≈
    (↑([i < n]
      ((Q[i] ⬝ (K[β[i]:ζ[i]:d]ᵀ + (K''[i][0:ζ[i]-β[i]:d] : Fin (Slice.length ⟨β[i], ζ[i], d⟩ n) → Fin d_z → ℝ)ᵀ)).softmax ⬝ (V[β[i]:ζ[i]:d] + (V''[i][0:ζ[i]-β[i]:d] : Fin (Slice.length ⟨β[i], ζ[i], d⟩ n) → Fin d_z → ℝ)))) : ℝ* ^ [n, d_z]) := by
-- proof
  intro β ζ K' V' K'' V'' hlen i s
  have hu := main
    (d := d) (l := l) (u := u) (n := n) (d_z := d_z) (Q := Q) (K := K) (V := V) (K' := K') (V' := V') h_sum
  refine (hu i s).trans (XEq.of.Eq ?_)
  simp only [Matrix.of_apply, GetElem.fin]
  apply congrArg Hyperreal.ofReal
  have hβ0 : β[i] ≥ 0 := by
    have : β[i] = ((i : ℤ) - l + 1) ⊔ ((i : ℤ) - l + 1) % (d : ℤ) := rfl
    rw [this]
    exact (Int.emod_nonneg _ (by exact_mod_cast NeZero.ne d)).trans (le_max_right _ _)
  let := Fact.mk (hlen i)
  have hKmat : (K''[i][0:ζ[i]-β[i]:d] : Fin (Slice.length ⟨β[i], ζ[i], d⟩ n) → Fin d_z → ℝ) = K'[i][β[i]:ζ[i]:d] := by
    simpa [K'', K'] using clipped_slice_eq (w := «w^K») (β := β) (ζ := ζ) (i := i) hβ0 (hlen i)
  have hVmat : (V''[i][0:ζ[i]-β[i]:d] : Fin (Slice.length ⟨β[i], ζ[i], d⟩ n) → Fin d_z → ℝ) = V'[i][β[i]:ζ[i]:d] := by
    simpa [V'', V'] using clipped_slice_eq (w := «w^V») (β := β) (ζ := ζ) (i := i) hβ0 (hlen i)
  have hR_K : (([j < (n ⊓ (l + u - 1))] K'[i][(n - 1) ⊓ ((j : ℕ) + (β[i] : ℕ))])[0:ζ[i]-β[i]:d] :
      Fin (Slice.length ⟨β[i], ζ[i], d⟩ n) → Fin d_z → ℝ) = K'[i][β[i]:ζ[i]:d] := by
    funext r a
    have h := slice_reindex_apply
      (F := K') (b := β[i]) (z := ζ i) (h_b := hβ0) (h_len := hlen i) i r a
    dsimp only at h
    rwa [← CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq] at h
  have hR_V : (([j < (n ⊓ (l + u - 1))] V'[i][(n - 1) ⊓ ((j : ℕ) + (β[i] : ℕ))])[0:ζ[i]-β[i]:d] :
      Fin (Slice.length ⟨β[i], ζ[i], d⟩ n) → Fin d_z → ℝ) = V'[i][β[i]:ζ[i]:d] := by
    funext r a
    have h := slice_reindex_apply
      (F := V') (b := β[i]) (z := ζ i) (h_b := hβ0) (h_len := hlen i) i r a
    dsimp only at h
    rwa [← CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq] at h
  erw [hR_K, hR_V, hKmat, hVmat]


-- created on 2021-12-26
-- updated on 2026-12-22
