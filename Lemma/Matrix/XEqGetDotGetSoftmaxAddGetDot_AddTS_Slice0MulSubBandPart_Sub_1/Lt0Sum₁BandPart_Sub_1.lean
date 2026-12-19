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
open Matrix (transpose)
open Hyperreal Vector
open scoped Transpose Matrix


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
  have hmain := Matrix.XEqMulSoftmaxAdd_MulSub_1Infty_Stack_VecMulSoftmax_Get_Slice.Lt0Sum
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

-- Use the row-count equality without unfolding both slice lengths during coercion.
attribute [local irreducible] Slice.length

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
  have := Matrix.All_EqLengthS.Lt0Sum₁BandPart_Sub_1 (d := d) (l := l) (u := u) h_sum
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
    rwa [← Matrix.CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq] at h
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
  rw [← Matrix.CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq] at hVmat
  erw [hKmat, hVmat]
  simp only [β, ζ, GetElem.fin]
  rfl


-- created on 2026-12-17
