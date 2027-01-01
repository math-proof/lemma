import Lemma.Matrix.XEqMulSoftmaxSub_Mul_Infty_Stack_VecMulSoftmax_Get_Slice.Lt0Sum₁BandPartGet1
import Instance.Coe.Int.Nat
import Instance.Coe.FunctionFin_Function.Matrix_Fin
import Mathlib.Data.Int.Notation
import Mathlib.Tactic.TypeStar
import Instance.Coe.FunctionFin.FunctionFin
import Instance.CoeOut.FunctionFinS.FunctionFin_Int
import Instance.Dot.FunctionFin.FunctionFin_Function.FunctionFin
import Lemma.Matrix.Dot.eq.Fun_MulGetS
import Lemma.Matrix.Add.eq.Fun_Add_Get
import Lemma.Matrix.Get_Slice.eq.Fun_OfFun_Get
import Def.Tensor.Tensor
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
import Lemma.Vector.GetCast.eq.Get.of.Eq
import Lemma.Vector.GetIndices.eq.AddToNatAdd_Mul_DivSub1Sign_2.of.Gt_0
import Lemma.Hyperreal.XEq.of.Eq
import Def.Order.Miscellaneous
import Mathlib.Data.Nat.Notation
import Def.Int.FinAddMul2_1.Nat
import Lemma.Int.Add_Clip_Neg.lt.AddMul2_1
open Matrix (transpose)
open Hyperreal Vector List Nat Matrix Int
open scoped Transpose Matrix
attribute [local irreducible] Slice.length -- Use the row-count equality without unfolding both slice lengths during coercion.
attribute [-instance] instCoeNDArrayMatrix instCoeTorchTensorMatrix instCoeTensorMatrix -- Keep ∞ scalar in the mask instead of broadcasting it to a square matrix.
set_option maxHeartbeats 999999


private lemma finProdFinEquiv_val {m n : ℕ}
-- given
  (i : Fin m) (j : Fin n) :
-- imply
  (finProdFinEquiv (i, j)).val = j.val + n * i.val :=
-- proof
  rfl

private lemma equivFin_rank3 {b m n : ℕ}
-- given
  (i : Fin b) (j : Fin m) (k : Fin n) :
-- imply
  ([b, m, n].equivFin (i, j, k, PUnit.unit)).val = i.val * (m * n) + (j.val * n + k.val) := by
-- proof
  have hk : ([n].equivFin (k, PUnit.unit)).val = k.val := by
    conv_lhs => unfold List.equivFin
    erw [Equiv.trans_apply, Equiv.prodCongr_apply]
    dsimp
    change (([].equivFin PUnit.unit).val + 1 * k.val) = k.val
    simp [List.equivFin]
  have hm : ([m, n].equivFin (j, k, PUnit.unit)).val = j.val * n + k.val := by
    conv_lhs => unfold List.equivFin
    erw [Equiv.trans_apply, Equiv.prodCongr_apply]
    dsimp
    erw [finProdFinEquiv_val, hk]
    ring
  conv_lhs => unfold List.equivFin
  erw [Equiv.trans_apply, Equiv.prodCongr_apply]
  dsimp
  erw [finProdFinEquiv_val, hm]
  ring

private lemma coe_matrix_batch
  {b m n : ℕ}
-- given
  (A : α ^ (m × n)) :
-- imply
  (A : α ^ (b × m × n)) =
    (((fun _ : Fin b => A) : Fin b → α ^ (m × n)) : α ^ (b × m × n)) := by
-- proof
  apply congrArg Torch.Tensor.mk
  funext x
  obtain ⟨i, j, k, u⟩ := x
  cases u
  simp [Function.Stack, NDArray.get, NDArray.item, NDArray.toVector, NDArray.Stack, NDArray.OfVector,
    Function.flatten, Function.map]
  apply congr (congrArg A ?_) ?_
  ·
    apply Fin.ext
    simp [Fin.divNat, Fin.modNat]
    have hn : k.val < n := k.isLt
    have hj : j.val < m := j.isLt
    have hjn : j.val * n + k.val < m * n := calc
      _ < j.val * n + n := Nat.add_lt_add_left hn _
      _ = (j.val + 1) * n := by ring
      _ ≤ m * n := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hj)
    rw [Nat.mod_eq_of_lt hjn, Nat.add_comm, Nat.mul_comm j.val,
      Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt hn), Nat.div_eq_of_lt hn]
    simp
  ·
    apply Fin.ext
    simp [Fin.modNat]
    exact Nat.mod_eq_of_lt k.isLt

private lemma stacked_eq_toTorch
  {b m n : ℕ}
-- given
  (A : α ^ (m × n)) :
-- imply
  (((fun _ : Fin b => A) : Fin b → α ^ (m × n)) : α ^ (b × m × n)) =
    (([_:b][j:m][k:n]{ data := fun _ ↦ A j k }).toTorch) := by
-- proof
  apply congrArg Torch.Tensor.mk
  funext x
  obtain ⟨i, j, k, u⟩ := x
  cases u
  simp [Function.Stack, NDArray.Stack, NDArray.OfVector, Function.flatten, Function.map]
  apply congr (congrArg A ?_) ?_
  ·
    apply Fin.ext
    simp [Fin.divNat, Fin.modNat]
    have hval := equivFin_rank3 i j k
    erw [hval]
    have hn : k.val < n := k.isLt
    have hj : j.val < m := j.isLt
    rw [Nat.add_comm, Nat.mul_comm i.val, Nat.add_mul_mod_self_left]
    have hjn : j.val * n + k.val < m * n := calc
      _ < j.val * n + n := Nat.add_lt_add_left hn _
      _ = (j.val + 1) * n := by ring
      _ ≤ m * n := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hj)
    rw [Nat.mod_eq_of_lt hjn, Nat.add_comm, Nat.mul_comm j.val, Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt hn)]
    simp [Nat.div_eq_of_lt hn]
  ·
    apply Fin.ext
    simp [Fin.modNat]
    erw [equivFin_rank3 i j k]
    rw [Nat.add_mod, Nat.mul_mod, Nat.mul_mod_left]
    simp [Nat.mod_eq_of_lt k.isLt]

private lemma add_batch
  [Add α]
  {b m n : ℕ}
-- given
  (A : α ^ (m × n)) (B : Fin b → α ^ (m × n)) :
-- imply
  (A : α ^ (b × m × n)) + (B : α ^ (b × m × n)) =
    ((fun i : Fin b => A + B[i]) : α ^ (b × m × n)) := by
-- proof
  rw [coe_matrix_batch, stacked_eq_toTorch]
  exact Add.eq.Fun_Add_Get.batch A B

/-- Dilated sliding-window attention uses the same strided slice for keys, values and relative position biases. -/
@[path]
private lemma direct_slice
  [NeZero (d : ℕ)] [NeZero (l : ℕ)] [NeZero (u : ℕ)]
  {n d_z : ℕ}
  {Q K V : ℝ ^ (n × d_z)}
  {K' V' : Fin n → ℝ ^ (n × d_z)}
-- given
  (h_sum : 0 < ((𝟙[n, n] : ℝ* ^ (n × n)).band_part (l - 1) (u - 1) d).sum₁) :
-- imply
  let β (i : Fin n) : ℤ := ((i : ℤ) - l + 1) ⊔ ((i : ℤ) - l + 1) % d
  let ζ (i : Fin n) : ℕ := n ⊓ ((i : ℕ) + u)
  ((((((Q[:, _] : ℝ ^ (n × 1 × d_z)) ⬝ ((Kᵀ : ℝ ^ (n × d_z × n)) + (K'ᵀ : ℝ ^ (n × d_z × n))) : Fin n → ℝ ^ (1 × n))[:, 0] : ℝ* ^ (n × n)) + ((𝟙[n, n] : ℝ* ^ (n × n)).band_part (l - 1) (u - 1) d - (𝟙[n, n] : ℝ* ^ (n × n))) * ∞).softmax[:, _] : ℝ* ^ (n × 1 × n)) ⬝ (((V : ℝ* ^ (n × d_z)) : ℝ* ^ (n × n × d_z)) + ((V' : Fin n → ℝ* ^ (n × d_z)) : ℝ* ^ (n × n × d_z))) : Fin n → ℝ* ^ (1 × d_z))[:, 0] ≈
    (↑([i < n] ((Q[i] ⬝ (K[β[i]:ζ[i]:d]ᵀ + K'[i][β[i]:ζ[i]:d]ᵀ)).softmax ⬝ (V[β[i]:ζ[i]:d] + V'[i][β[i]:ζ[i]:d]))) : ℝ* ^ (n × d_z)) := by
-- proof
  intro β ζ
  let A : ℝ ^ (n × n) := Matrix.of fun p q => ∑ t, Q p t * (K q t + K' p q t)
  have hscoreℝ :
    (((Q[:, _] : ℝ ^ (n × 1 × d_z)) ⬝ ((Kᵀ : ℝ ^ (n × d_z × n)) + (K'ᵀ : ℝ ^ (n × d_z × n))) :
      Fin n → ℝ ^ (1 × n))[:, 0] : ℝ ^ (n × n)) =
      A := by
    erw [Get_Slice.eq.Fun_OfFun_Get, add_batch]
    simp only [Dot.eq.Fun_MulGetS]
    ext p q
    change ((of fun x j => Q p j) * (Kᵀ + K'ᵀ p)) 0 q = ∑ t, Q p t * (K q t + K' p q t)
    rw [Matrix.mul_apply]
    simp [Transpose.transpose, Matrix.transpose_apply, Matrix.add_apply]
  have hscore :
    ((((Q[:, _] : ℝ ^ (n × 1 × d_z)) ⬝ ((Kᵀ : ℝ ^ (n × d_z × n)) + (K'ᵀ : ℝ ^ (n × d_z × n))) :
      Fin n → ℝ ^ (1 × n))[:, 0] : ℝ ^ (n × n)) : ℝ* ^ (n × n)) =
      (A : ℝ* ^ (n × n)) :=
    congrArg (fun M : ℝ ^ (n × n) => (M : ℝ* ^ (n × n))) hscoreℝ
  rw [hscore]
  erw [Get_Slice.eq.Fun_OfFun_Get, add_batch]
  simp only [Dot.eq.Fun_MulGetS]
  intro i s
  have hl : ((l - 1 : ℕ) : ℤ) = (l : ℤ) - 1 := by
    rw [Nat.cast_sub (Nat.succ_le_of_lt (NeZero.pos l))]
    norm_num
  have hmain := XEqMulSoftmaxSub_Mul_Infty_Stack_VecMulSoftmax_Get_Slice.Lt0Sum₁BandPartGet1
    (n := n) (d_z := d_z) (l := l - 1) (u := u - 1) (d := d) (α := ℝ*) h_sum A
    (V + V'[i])
  have hbr :
    ((A : ℝ* ^ (n × n)) + ((𝟙[n, n] : ℝ* ^ (n × n)).band_part (l - 1) (u - 1) d - (𝟙[n, n] : ℝ* ^ (n × n))) * ∞) =
      ((A : ℝ* ^ (n × n)) - ((𝟙[n, n] : ℝ* ^ (n × n)) - (𝟙[n, n] : ℝ* ^ (n × n)).band_part (l - 1) (u - 1) d) * ∞) := by
    ext p q
    change (A : ℝ* ^ (n × n)) p q + ((𝟙[n, n] : ℝ* ^ (n × n)).band_part (l - 1) (u - 1) d - (𝟙[n, n] : ℝ* ^ (n × n))) p q * ∞ =
      (A : ℝ* ^ (n × n)) p q - ((𝟙[n, n] : ℝ* ^ (n × n)) - (𝟙[n, n] : ℝ* ^ (n × n)).band_part (l - 1) (u - 1) d) p q * ∞
    simp only [Matrix.sub_apply, Matrix.of_apply, Nat.cast_one]
    ring
  rw [← hbr] at hmain
  refine HasEquiv.Equiv.trans ?_ ((hmain i s).trans (XEq.of.Eq ?_))
  ·
    apply XEq.of.Eq
    simp [Matrix.col]
    erw [Matrix.transpose_apply, Matrix.mul_apply]
  ·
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
  {F : Fin n → ℝ ^ (n × d_z)}
  {b : ℤ}
-- given
  (h_b : b ≥ 0)
  (h_len : (⟨0, (z : ℤ) - b, (d : ℤ)⟩ : Slice).length (n ⊓ (l + u - 1)) =
    (⟨b, (z : ℤ), (d : ℤ)⟩ : Slice).length n)
  (i : Fin n) (r : Fin (Slice.length ⟨b, (z : ℤ), (d : ℤ)⟩ n)) (a : Fin d_z) :
-- imply
  let F'' : ℝ ^ (n ⊓ (l + u - 1) × d_z) :=
    [j < (n ⊓ (l + u - 1))] [t < d_z]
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
  set j' : Fin ((⟨0, (z : ℤ) - b, (d : ℤ)⟩ : Slice).length (n ⊓ (l + u - 1))) :=
    (finCongr h_len).symm r with hj'def
  have hj'val : (j' : ℕ) = (r : ℕ) := by
    simp [hj'def, finCongr_symm, finCongr_apply, Fin.val_cast]
  have h_idx0 : ((⟨0, (z : ℤ) - b, (d : ℤ)⟩ : Slice).indices
      (n ⊓ (l + u - 1)) j' : ℕ) = d * (j' : ℕ) := by
    have h := GetIndices.eq.AddToNatAdd_Mul_DivSub1Sign_2.of.Gt_0.fun
      (a := (0 : ℤ)) (b := (z : ℤ) - b) (N := n ⊓ (l + u - 1)) (d := d) hd j'
    have hA0 : (Slice.Add_Mul_DivSub1Sign_2 (n ⊓ (l + u - 1)) (0 : ℤ)).toNat = 0 := by
      have h0 : Slice.Add_Mul_DivSub1Sign_2 (n ⊓ (l + u - 1)) (0 : ℤ) = ((0 : ℕ) : ℤ) := by
        rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, Nat.EqAdd_Mul_DivSub1Sign_2]
      rw [h0, Int.toNat_natCast]
    rw [hA0, Nat.zero_add] at h
    exact_mod_cast h
  have h_idxβ : ((⟨b, (z : ℤ), (d : ℤ)⟩ : Slice).indices n r : ℕ) =
      b.toNat + d * (r : ℕ) := by
    have h := GetIndices.eq.AddToNatAdd_Mul_DivSub1Sign_2.of.Gt_0.fun
      (a := b) (b := (z : ℤ)) (N := n) (d := d) hd r
    have hstart : Slice.Add_Mul_DivSub1Sign_2 n b = (b.toNat : ℤ) := by
      have hb : (b.toNat : ℤ) = b := Int.toNat_of_nonneg h_b
      rw [← hb]
      exact n.EqAdd_Mul_DivSub1Sign_2 b.toNat
    rw [hstart, Int.toNat_natCast] at h
    exact_mod_cast h
  have hq_lt : b.toNat + d * (r : ℕ) < n := by
    rw [← h_idxβ]
    exact ((⟨b, (z : ℤ), (d : ℤ)⟩ : Slice).indices n r).isLt
  refine congrArg (fun z' : Fin n => F[i] z' a) ?_
  apply Fin.ext
  change (n - 1) ⊓ (((⟨0, (z : ℤ) - b, (d : ℤ)⟩ : Slice).indices
    (n ⊓ (l + u - 1)) j' : ℕ) + b.toNat) =
    ((⟨b, (z : ℤ), (d : ℤ)⟩ : Slice).indices n r : ℕ)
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
  {Q K V : ℝ ^ (n × d_z)}
  {K' V' : Fin n → ℝ ^ (n × d_z)}
-- given
  (h_sum : 0 < ((𝟙[n, n] : ℝ* ^ (n × n)).band_part (l - 1) (u - 1) d).sum₁) :
-- imply
  let β (i : Fin n) : ℤ := ((i : ℤ) - l + 1) ⊔ ((i : ℤ) - l + 1) % d
  let ζ (i : Fin n) : ℕ := n ⊓ ((i : ℕ) + u)
  let K'' (i : Fin n) : ℝ ^ (n ⊓ (l + u - 1) × d_z) :=
    [j < (n ⊓ (l + u - 1))]
      K'[i][(n - 1) ⊓ ((j : ℕ) + (β[i] : ℕ))]
  let V'' (i : Fin n) : ℝ ^ (n ⊓ (l + u - 1) × d_z) :=
    [j < (n ⊓ (l + u - 1))]
      V'[i][(n - 1) ⊓ ((j : ℕ) + (β[i] : ℕ))]
  have := All_EqLengthS.Lt0Sum₁BandPart_Sub_1 (d := d) (l := l) (u := u) h_sum
  letI := fun i : Fin n => Fact.mk (this i)
  ((((((Q[:, _] : ℝ ^ (n × 1 × d_z)) ⬝ ((Kᵀ : ℝ ^ (n × d_z × n)) + (K'ᵀ : ℝ ^ (n × d_z × n))) : Fin n → ℝ ^ (1 × n))[:, 0] : ℝ* ^ (n × n)) + ((𝟙[n, n] : ℝ* ^ (n × n)).band_part (l - 1) (u - 1) d - (𝟙[n, n] : ℝ* ^ (n × n))) * ∞).softmax[:, _] : ℝ* ^ (n × 1 × n)) ⬝ (((V : ℝ* ^ (n × d_z)) : ℝ* ^ (n × n × d_z)) + ((V' : Fin n → ℝ* ^ (n × d_z)) : ℝ* ^ (n × n × d_z))) : Fin n → ℝ* ^ (1 × d_z))[:, 0] ≈
    (↑([i < n]
      ((Q[i] ⬝ (K[β[i]:ζ[i]:d]ᵀ + (K''[i][0:ζ[i]-β[i]:d] : Fin (Slice.length ⟨β[i], ζ[i], d⟩ n) → Fin d_z → ℝ)ᵀ)).softmax ⬝ (V[β[i]:ζ[i]:d] + (V''[i][0:ζ[i]-β[i]:d] : Fin (Slice.length ⟨β[i], ζ[i], d⟩ n) → Fin d_z → ℝ)))) : ℝ* ^ (n × d_z)) := by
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

private lemma compact_prefix_length
  [NeZero (d : ℕ)]
  {n m ζ b : ℕ}
-- given
  (h_b : b ≤ ζ)
  (h_n : ζ ≤ n)
  (h_w : ζ - b ≤ m) :
-- imply
  (⟨0, ⌈((ζ : ℚ) - b) / d⌉, 1⟩ : Slice).length ((m + d - 1) / d) =
    (⟨(b : ℤ), (ζ : ℤ), (d : ℤ)⟩ : Slice).length n := by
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
  (h_sum : 0 < ((𝟙[n, n] : ℝ* ^ (n × n)).band_part (l - 1) (u - 1) d).sum₁)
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
  (h_sum : 0 < ((𝟙[n, n] : ℝ* ^ (n × n)).band_part (l - 1) (u - 1) d).sum₁)
  (h_β : ∀ i : Fin n, β[i] = ((i : ℤ) - l + 1) ⊔ ((i : ℤ) - l + 1) % d)
  (h_ζ : ∀ i : Fin n, ζ[i] = n ⊓ ((i : ℕ) + u))
  (i : Fin n) :
-- imply
  (⟨0, ⌈((ζ[i] : ℚ) - β[i]) / d⌉, 1⟩ : Slice).length (⌈((n ⊓ (l + u - 1) : ℕ) : ℚ) / d⌉ : ℕ) =
    (⟨β[i], (ζ[i] : ℤ), (d : ℤ)⟩ : Slice).length n := by
-- proof
  obtain ⟨h_β0, h_βζ, h_n, h_w⟩ := window_facts h_sum h_β h_ζ i
  have h_len0 := compact_prefix_length (d := d) (n := n) (m := n ⊓ (l + u - 1)) (ζ := ζ[i]) (b := β[i].toNat) (Nat.le_of_lt h_βζ) h_n h_w
  have h_βz : β[i] = (β[i].toNat : ℤ) := (Int.toNat_of_nonneg h_β0).symm
  have h_βq : (β[i] : ℚ) = (β[i].toNat : ℚ) := by
    exact_mod_cast h_βz
  have h_ceil_nat : (⌈((n ⊓ (l + u - 1) : ℕ) : ℚ) / d⌉ : ℕ) =
      (n ⊓ (l + u - 1) + d - 1) / d := by
    have hd : 0 < d := NeZero.pos d
    have h := Ceil.eq.DivAddSub_1 (α := ℚ) (n ⊓ (l + u - 1)) d
    rw [h]
    have h_num : (d : ℤ) - 1 + (n ⊓ (l + u - 1) : ℕ) =
        ((n ⊓ (l + u - 1) + d - 1 : ℕ) : ℤ) := by omega
    rw [h_num, Int.ofNat_ediv_ofNat, Int.toNat_natCast]
  rwa [h_ceil_nat, h_βq, h_βz]

private lemma clipped_slice_eq
  [NeZero (d : ℕ)] [NeZero (l : ℕ)] [NeZero (u : ℕ)]
  {n d_z k : ℕ}
  {w : ℝ ^ (2 * k + 1 × d_z)}
  {β : Fin n → ℤ}
  {ζ : Fin n → ℕ}
  {i : Fin n}
-- given
  (h_b : β[i] ≥ 0)
  (h_len : (⟨0, (ζ[i] : ℤ) - β[i], (d : ℤ)⟩ : Slice).length (n ⊓ (l + u - 1)) =
    (⟨β[i], (ζ[i] : ℤ), (d : ℤ)⟩ : Slice).length n) :
-- imply
  let K'' : ℝ ^ (n ⊓ (l + u - 1) × d_z) :=
    [j < (n ⊓ (l + u - 1))]
      w[(((k : ℤ) + clip ((j : ℤ) - i + β[i]) (-k) k : ℤ) : ℕ)]'((clipped_index k ((j : ℤ) - i + β[i])).isLt)
  let K' : ℝ ^ (n × d_z) :=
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
  set j' : Fin ((⟨0, (ζ[i] : ℤ) - β[i], (d : ℤ)⟩ : Slice).length (n ⊓ (l + u - 1))) :=
    (finCongr h_len).symm r with hj'def
  have hj'val : (j' : ℕ) = (r : ℕ) := by
    simp [hj'def, finCongr_symm, finCongr_apply, Fin.val_cast]
  have h_idx0 : ((⟨0, (ζ[i] : ℤ) - β[i], (d : ℤ)⟩ : Slice).indices
      (n ⊓ (l + u - 1)) j' : ℕ) = d * (j' : ℕ) := by
    have h := GetIndices.eq.AddToNatAdd_Mul_DivSub1Sign_2.of.Gt_0.fun
      (a := (0 : ℤ)) (b := (ζ[i] : ℤ) - β[i]) (N := n ⊓ (l + u - 1)) (d := d) hd j'
    have hA0 : (Slice.Add_Mul_DivSub1Sign_2 (n ⊓ (l + u - 1)) (0 : ℤ)).toNat = 0 := by
      have h0 : Slice.Add_Mul_DivSub1Sign_2 (n ⊓ (l + u - 1)) (0 : ℤ) = ((0 : ℕ) : ℤ) := by
        rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, Nat.EqAdd_Mul_DivSub1Sign_2]
      rw [h0, Int.toNat_natCast]
    rw [hA0, Nat.zero_add] at h
    exact_mod_cast h
  have h_idxβ : ((⟨β[i], (ζ[i] : ℤ), (d : ℤ)⟩ : Slice).indices n r : ℕ) =
      β[i].toNat + d * (r : ℕ) := by
    have h := GetIndices.eq.AddToNatAdd_Mul_DivSub1Sign_2.of.Gt_0.fun
      (a := β[i]) (b := (ζ[i] : ℤ)) (N := n) (d := d) hd r
    have hstart : Slice.Add_Mul_DivSub1Sign_2 n β[i] = (β[i].toNat : ℤ) := by
      have hb : (β[i].toNat : ℤ) = β[i] := Int.toNat_of_nonneg h_b
      rw [← hb]
      exact n.EqAdd_Mul_DivSub1Sign_2 β[i].toNat
    rw [hstart, Int.toNat_natCast] at h
    exact_mod_cast h
  have h_arg : (((⟨0, (ζ[i] : ℤ) - β[i], (d : ℤ)⟩ : Slice).indices
      (n ⊓ (l + u - 1)) j' : ℤ) - i + β[i]) =
      (((⟨β[i], (ζ[i] : ℤ), (d : ℤ)⟩ : Slice).indices n r : ℕ) : ℤ) - i := by
    rw [show ((⟨0, (ζ[i] : ℤ) - β[i], (d : ℤ)⟩ : Slice).indices
        (n ⊓ (l + u - 1)) j' : ℤ) = (d * (j' : ℕ) : ℕ) by exact_mod_cast h_idx0]
    rw [show ((⟨β[i], (ζ[i] : ℤ), (d : ℤ)⟩ : Slice).indices n r : ℕ) = β[i].toNat + d * (r : ℕ) from h_idxβ]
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
  (h_sum : 0 < ((𝟙[n, n] : ℝ* ^ (n × n)).band_part (l - 1) (u - 1) d).sum₁)
  (h_β : ∀ i : Fin n, β[i] = ((i : ℤ) - l + 1) ⊔ ((i : ℤ) - l + 1) % d)
  (h_ζ : ∀ i : Fin n, ζ[i] = n ⊓ ((i : ℕ) + u))
  (i : Fin n) :
-- imply
  (⟨0, (ζ[i] : ℤ) - β[i], (d : ℤ)⟩ : Slice).length (n ⊓ (l + u - 1)) =
    (⟨β[i], (ζ[i] : ℤ), (d : ℤ)⟩ : Slice).length n := by
-- proof
  simpa [h_β i, h_ζ i] using All_EqLengthS.Lt0Sum₁BandPart_Sub_1 (d := d) (l := l) (u := u) (n := n) h_sum i

private lemma compact_entry
  [NeZero (d : ℕ)] [NeZero (l : ℕ)] [NeZero (u : ℕ)]
  {n d_z k r : ℕ}
  {K' : Fin n → ℝ ^ (n × d_z)}
  {β : Fin n → ℤ}
  {ζ : Fin n → ℕ}
  {w : ℝ ^ (2 * k + 1 × d_z)}
  {K'' : Fin n → ℝ ^ ((⌈((n ⊓ (l + u - 1) : ℕ) : ℚ) / d⌉ : ℕ) × d_z)}
  {i : Fin n}
-- given
  (h_sum : 0 < ((𝟙[n, n] : ℝ* ^ (n × n)).band_part (l - 1) (u - 1) d).sum₁)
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
  let K_nc : ℝ ^ (n ⊓ (l + u - 1) × d_z) :=
    [j < (n ⊓ (l + u - 1))]
      K'[i][(n - 1) ⊓ ((j : ℕ) + (β[i] : ℕ))]
  have h_len := compact_len (d := d) (l := l) (u := u) h_sum h_β h_ζ i
  change K''[i][(⟨r, h_c⟩ : Fin (⌈((n ⊓ (l + u - 1) : ℕ) : ℚ) / d⌉ : ℕ))][a] =
    K_nc[(⟨d * r, h_dr⟩ : Fin (n ⊓ (l + u - 1)))][a]
  obtain ⟨h_β0, h_βζ, h_n, _⟩ := window_facts h_sum h_β h_ζ i
  have h_d : d > 0 := NeZero.pos d
  have h_βz : β[i] = (β[i].toNat : ℤ) := (Int.toNat_of_nonneg h_β0).symm
  have h_βq : (β[i] : ℚ) = (β[i].toNat : ℚ) := by
    exact_mod_cast h_βz
  have h_ceil : ⌈((ζ[i] : ℚ) - β[i]) / d⌉ = (c : ℤ) := by
    rw [h_βq, ceil_div_eq (Nat.le_of_lt h_βζ)]
  have h_len_c := h_len
  rw [h_ceil] at h_len_c
  have h_rc : r < c := by
    rw [← h_len_c, LengthSlice.eq.Min] at h_r
    exact lt_of_lt_of_le h_r inf_le_left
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

private lemma zero_start_index
  [NeZero (d : ℕ)]
  {n : ℕ} {b : ℤ}
-- given
  (j : Fin (Slice.length ⟨0, b, (d : ℤ)⟩ n)) :
-- imply
  (Slice.indices ⟨0, b, (d : ℤ)⟩ n j : ℕ) = d * j.val := by
-- proof
  have h := GetIndices.eq.AddToNatAdd_Mul_DivSub1Sign_2.of.Gt_0.fun (a := 0) (b := b) (N := n) (NeZero.pos d) j
  rw [EqAdd_Mul_DivSub1Sign_2.zero, Int.toNat_zero, Nat.zero_add] at h
  exact_mod_cast h

private lemma compact_slice_of_entries
  [NeZero (d : ℕ)]
  {m n p : ℕ} {a b : ℤ}
  {x : Fin m → α} {y : Fin n → α}
-- given
  (h_x : Slice.length ⟨0, a, 1⟩ m = p)
  (h_y : Slice.length ⟨0, b, (d : ℤ)⟩ n = p)
  (h : ∀ (j : Fin p) (h_m : j.val < m) (h_n : d * j.val < n),
    x ⟨j.val, h_m⟩ = y ⟨d * j.val, h_n⟩) :
-- imply
  cast (congrArg (fun k => Fin k → α) h_x) (x.getSliceFin ⟨0, a, 1⟩) =
    cast (congrArg (fun k => Fin k → α) h_y) (y.getSliceFin ⟨0, b, (d : ℤ)⟩) := by
-- proof
  funext j
  rw [GetCast.eq.Get.of.Eq.fun h_x, GetCast.eq.Get.of.Eq.fun h_y]
  let r := Slice.indices ⟨0, a, 1⟩ m (j.cast h_x.symm)
  let s := Slice.indices ⟨0, b, (d : ℤ)⟩ n (j.cast h_y.symm)
  have hr : r.val = j.val := by
    exact (zero_start_index (d := 1) (b := a) (n := m) (j.cast h_x.symm)).trans (Nat.one_mul _)
  have hs : s.val = d * j.val := zero_start_index (d := d) (b := b) (n := n) (j.cast h_y.symm)
  change x[r] = y[s]
  exact (congrArg x (Fin.ext hr)).trans ((h j (hr ▸ r.isLt) (hs ▸ s.isLt)).trans (congrArg y (Fin.ext hs.symm)))

private lemma compact_slice
  [NeZero (d : ℕ)] [NeZero (l : ℕ)] [NeZero (u : ℕ)]
  {n d_z k : ℕ}
  {A' : Fin n → ℝ ^ (n × d_z)}
  {β : Fin n → ℤ}
  {ζ : Fin n → ℕ}
  {w : ℝ ^ (2 * k + 1 × d_z)}
  {A'' : Fin n → ℝ ^ ((⌈((n ⊓ (l + u - 1) : ℕ) : ℚ) / d⌉ : ℕ) × d_z)}
  {i : Fin n}
-- given
  (h_sum : 0 < ((𝟙[n, n] : ℝ* ^ (n × n)).band_part (l - 1) (u - 1) d).sum₁)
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
  refine compact_slice_of_entries (d := d) (compact_len h_sum h_β h_ζ i) (shift_len h_sum h_β h_ζ i) ?_
  intro p h_c h_dr
  funext t
  exact compact_entry h_sum h_β h_ζ h_A h_A' p.isLt h_c h_dr t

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
  {Q K V : ℝ ^ (n × d_z)}
  {«w^K» «w^V» : ℝ ^ (2 * k + 1 × d_z)}
-- given
  (h_sum : 0 < ((𝟙[n, n] : ℝ* ^ (n × n)).band_part (l - 1) (u - 1) d).sum₁) :
-- imply
  let β (i : Fin n) : ℤ := ((i : ℤ) - l + 1) ⊔ ((i : ℤ) - l + 1) % d
  let ζ (i : Fin n) : ℕ := n ⊓ ((i : ℕ) + u)
  let K' (i : Fin n) : ℝ ^ (n × d_z) :=
    [j < n]
      «w^K»[(((k : ℤ) + clip ((j : ℤ) - i) (-k) k : ℤ) : ℕ)]'((clipped_index k ((j : ℤ) - i)).isLt)
  let V' (i : Fin n) : ℝ ^ (n × d_z) :=
    [j < n]
      «w^V»[(((k : ℤ) + clip ((j : ℤ) - i) (-k) k : ℤ) : ℕ)]'((clipped_index k ((j : ℤ) - i)).isLt)
  let K'' (i : Fin n) : ℝ ^ (n ⊓ (l + u - 1) × d_z) :=
    [j < (n ⊓ (l + u - 1))]
      «w^K»[(((k : ℤ) + clip ((j : ℤ) - i + β[i]) (-k) k : ℤ) : ℕ)]'((clipped_index k ((j : ℤ) - i + β[i])).isLt)
  let V'' (i : Fin n) : ℝ ^ (n ⊓ (l + u - 1) × d_z) :=
    [j < (n ⊓ (l + u - 1))]
      «w^V»[(((k : ℤ) + clip ((j : ℤ) - i + β[i]) (-k) k : ℤ) : ℕ)]'((clipped_index k ((j : ℤ) - i + β[i])).isLt)
  have := All_EqLengthS.Lt0Sum₁BandPart_Sub_1 (d := d) (l := l) (u := u) h_sum
  letI := fun i : Fin n => Fact.mk (this i)
  ((((((Q[:, _] : ℝ ^ (n × 1 × d_z)) ⬝ ((Kᵀ : ℝ ^ (n × d_z × n)) + (K'ᵀ : ℝ ^ (n × d_z × n))) : Fin n → ℝ ^ (1 × n))[:, 0] : ℝ* ^ (n × n)) + ((𝟙[n, n] : ℝ* ^ (n × n)).band_part (l - 1) (u - 1) d - (𝟙[n, n] : ℝ* ^ (n × n))) * ∞).softmax[:, _] : ℝ* ^ (n × 1 × n)) ⬝ (((V : ℝ* ^ (n × d_z)) : ℝ* ^ (n × n × d_z)) + ((V' : Fin n → ℝ* ^ (n × d_z)) : ℝ* ^ (n × n × d_z))) : Fin n → ℝ* ^ (1 × d_z))[:, 0] ≈
    (↑([i < n]
      ((Q[i] ⬝ (K[β[i]:ζ[i]:d]ᵀ + (K''[i][0:ζ[i]-β[i]:d] : Fin (Slice.length ⟨β[i], ζ[i], d⟩ n) → Fin d_z → ℝ)ᵀ)).softmax ⬝ (V[β[i]:ζ[i]:d] + (V''[i][0:ζ[i]-β[i]:d] : Fin (Slice.length ⟨β[i], ζ[i], d⟩ n) → Fin d_z → ℝ)))) : ℝ* ^ (n × d_z)) := by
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
  {Q K V : ℝ ^ (n × d_z)}
  {«w^K» «w^V» : ℝ ^ (2 * k + 1 × d_z)}
-- given
  (h_sum : 0 < ((𝟙[n, n] : ℝ* ^ (n × n)).band_part (l - 1) (u - 1) d).sum₁) :
-- imply
  let β (i : Fin n) : ℤ := ((i : ℤ) - l + 1) ⊔ ((i : ℤ) - l + 1) % d
  let ζ (i : Fin n) : ℕ := n ⊓ ((i : ℕ) + u)
  let K' (i : Fin n) : ℝ ^ (n × d_z) :=
    [j < n]
      «w^K»[(((k : ℤ) + clip ((j : ℤ) - i) (-k) k : ℤ) : ℕ)]'((clipped_index k ((j : ℤ) - i)).isLt)
  let V' (i : Fin n) : ℝ ^ (n × d_z) :=
    [j < n]
      «w^V»[(((k : ℤ) + clip ((j : ℤ) - i) (-k) k : ℤ) : ℕ)]'((clipped_index k ((j : ℤ) - i)).isLt)
  let K'' (i : Fin n) : ℝ ^ ((⌈((n ⊓ (l + u - 1) : ℕ) : ℚ) / d⌉ : ℕ) × d_z) :=
    [j < (⌈((n ⊓ (l + u - 1) : ℕ) : ℚ) / d⌉ : ℕ)]
      «w^K»[(((k : ℤ) + clip ((j : ℤ) * d + β[i] - i) (-k) k : ℤ) : ℕ)]'((clipped_index k ((j : ℤ) * d + β[i] - i)).isLt)
  let V'' (i : Fin n) : ℝ ^ ((⌈((n ⊓ (l + u - 1) : ℕ) : ℚ) / d⌉ : ℕ) × d_z) :=
    [j < (⌈((n ⊓ (l + u - 1) : ℕ) : ℚ) / d⌉ : ℕ)]
      «w^V»[(((k : ℤ) + clip ((j : ℤ) * d + β[i] - i) (-k) k : ℤ) : ℕ)]'((clipped_index k ((j : ℤ) * d + β[i] - i)).isLt)
  have := compact_len (d := d) (l := l) (u := u) (n := n) (β := β) (ζ := ζ) h_sum (fun _ => rfl) (fun _ => rfl)
  letI := fun i : Fin n => Fact.mk (this i)
  ((((((Q[:, _] : ℝ ^ (n × 1 × d_z)) ⬝ ((Kᵀ : ℝ ^ (n × d_z × n)) + (K'ᵀ : ℝ ^ (n × d_z × n))) : Fin n → ℝ ^ (1 × n))[:, 0] : ℝ* ^ (n × n)) + ((𝟙[n, n] : ℝ* ^ (n × n)).band_part (l - 1) (u - 1) d - (𝟙[n, n] : ℝ* ^ (n × n))) * ∞).softmax[:, _] : ℝ* ^ (n × 1 × n)) ⬝ (((V : ℝ* ^ (n × d_z)) : ℝ* ^ (n × n × d_z)) + ((V' : Fin n → ℝ* ^ (n × d_z)) : ℝ* ^ (n × n × d_z))) : Fin n → ℝ* ^ (1 × d_z))[:, 0] ≈
    (↑([i < n]
      ((Q[i] ⬝ (K[β[i]:ζ[i]:d]ᵀ + (K''[i][:⌈((ζ[i] : ℚ) - β[i]) / d⌉] : Fin (Slice.length ⟨β[i], ζ[i], d⟩ n) → Fin d_z → ℝ)ᵀ)).softmax ⬝ (V[β[i]:ζ[i]:d] + (V''[i][:⌈((ζ[i] : ℚ) - β[i]) / d⌉] : Fin (Slice.length ⟨β[i], ζ[i], d⟩ n) → Fin d_z → ℝ)))) : ℝ* ^ (n × d_z)) := by
-- proof
  intro β ζ K' V' K'' V'' h_len i s
  have h_β : ∀ i : Fin n, β[i] = ((i : ℤ) - l + 1) ⊔ ((i : ℤ) - l + 1) % d := fun _ => rfl
  have h_ζ : ∀ i : Fin n, ζ[i] = n ⊓ ((i : ℕ) + u) := fun _ => rfl
  have h_K' : ∀ (i : Fin n) (m : Fin (⌈((n ⊓ (l + u - 1) : ℕ) : ℚ) / d⌉ : ℕ)) (t : Fin d_z), K''[i][m][t] = «w^K»[clipped_index k ((m : ℤ) * d + β[i] - i)][t] :=
    fun _ _ _ => rfl
  have h_V' : ∀ (i : Fin n) (m : Fin (⌈((n ⊓ (l + u - 1) : ℕ) : ℚ) / d⌉ : ℕ)) (t : Fin d_z), V''[i][m][t] = «w^V»[clipped_index k ((m : ℤ) * d + β[i] - i)][t] :=
    fun _ _ _ => rfl
  have h_M := stepped_slice (d := d) (l := l) (u := u) (n := n) (d_z := d_z) (Q := Q) (K := K) (V := V) («w^K» := «w^K») («w^V» := «w^V») h_sum
  refine (h_M i s).trans (XEq.of.Eq ?_)
  simp only [Matrix.of_apply, GetElem.fin]
  apply congrArg Hyperreal.ofReal
  have hβ0 : β[i] ≥ 0 := by
    have : β[i] = ((i : ℤ) - l + 1) ⊔ ((i : ℤ) - l + 1) % (d : ℤ) := rfl
    rw [this]
    exact (Int.emod_nonneg _ (by exact_mod_cast NeZero.ne d)).trans (le_max_right _ _)
  let K_nc : ℝ ^ (n ⊓ (l + u - 1) × d_z) :=
    [j < (n ⊓ (l + u - 1))]
      K'[i][(n - 1) ⊓ ((j : ℕ) + (β[i] : ℕ))]
  let V_nc : ℝ ^ (n ⊓ (l + u - 1) × d_z) :=
    [j < (n ⊓ (l + u - 1))]
      V'[i][(n - 1) ⊓ ((j : ℕ) + (β[i] : ℕ))]
  have h_leni := h_len i
  have h_shifti := shift_len (d := d) (l := l) (u := u) h_sum h_β h_ζ i
  let := Fact.mk h_leni
  let := Fact.mk h_shifti
  have hKmat := clipped_slice_eq (w := «w^K») (β := β) (ζ := ζ) (i := i) hβ0 h_shifti
  have hVmat := clipped_slice_eq (w := «w^V») (β := β) (ζ := ζ) (i := i) hβ0 h_shifti
  dsimp only at hKmat hVmat
  have h_Kslice :
    (K''[i][:⌈((ζ[i] : ℚ) - β[i]) / d⌉] : Fin (Slice.length ⟨β[i], ζ[i], d⟩ n) → Fin d_z → ℝ) =
      (K_nc[0:ζ[i] - β[i]:d] : Fin (Slice.length ⟨β[i], ζ[i], d⟩ n) → Fin d_z → ℝ) := by
    simpa only [K_nc] using compact_slice (β := β) (ζ := ζ) (k := k) h_sum h_β h_ζ (fun _ _ _ => rfl) h_K'
  have h_Vslice :
    (V''[i][:⌈((ζ[i] : ℚ) - β[i]) / d⌉] : Fin (Slice.length ⟨β[i], ζ[i], d⟩ n) → Fin d_z → ℝ) =
      (V_nc[0:ζ[i] - β[i]:d] : Fin (Slice.length ⟨β[i], ζ[i], d⟩ n) → Fin d_z → ℝ) := by
    simpa only [V_nc] using compact_slice (β := β) (ζ := ζ) (k := k) h_sum h_β h_ζ (fun _ _ _ => rfl) h_V'
  have hR_K : (([j < (n ⊓ (l + u - 1))] K'[i][(n - 1) ⊓ ((j : ℕ) + (β[i] : ℕ))])[0:ζ[i]-β[i]:d] :
      Fin (Slice.length ⟨β[i], ζ[i], d⟩ n) → Fin d_z → ℝ) = K'[i][β[i]:ζ[i]:d] := by
    funext r a
    have h := slice_reindex_apply
      (F := K') (b := β[i]) (z := ζ i) (h_b := hβ0) (h_len := h_shifti) i r a
    dsimp only at h
    rwa [← CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq] at h
  have hR_V : (([j < (n ⊓ (l + u - 1))] V'[i][(n - 1) ⊓ ((j : ℕ) + (β[i] : ℕ))])[0:ζ[i]-β[i]:d] :
      Fin (Slice.length ⟨β[i], ζ[i], d⟩ n) → Fin d_z → ℝ) = V'[i][β[i]:ζ[i]:d] := by
    funext r a
    have h := slice_reindex_apply
      (F := V') (b := β[i]) (z := ζ i) (h_b := hβ0) (h_len := h_shifti) i r a
    dsimp only at h
    rwa [← CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq] at h
  erw [hKmat, hVmat, h_Kslice, h_Vslice, ← hR_K, ← hR_V]

private lemma indexed_compact_slice
  [NeZero (n : ℕ)] [NeZero (d : ℕ)] [NeZero (l : ℕ)] [NeZero (u : ℕ)]
  {d_z k : ℕ}
  {r β : Fin n → ℤ}
  {w : ℝ ^ (2 * k + 1 × d_z)}
  {ζ : Fin n → ℕ}
  {A : Fin n → ℝ ^ (n ⊓ (l + u - 1) × d_z)}
  {K'' : Fin n → ℝ ^ ((⌈((n ⊓ (l + u - 1) : ℕ) : ℚ) / d⌉ : ℕ) × d_z)}
  {i : Fin n}
-- given
  (h_sum : 0 < ((𝟙[n, n] : ℝ* ^ (n × n)).band_part (l - 1) (u - 1) d).sum₁)
  (h_β : ∀ i : Fin n, β[i] = ((i : ℤ) - l + 1) ⊔ ((i : ℤ) - l + 1) % d)
  (h_ζ : ∀ i : Fin n, ζ[i] = n ⊓ ((i : ℕ) + u))
  (h_A : ∀ (i : Fin n) (j : Fin (n ⊓ (l + u - 1))) (t : Fin d_z),
    A[i][j][t] = (w[(((k : ℤ) + clip (r[(n - 1) ⊓ ((j : ℕ) + (β[i] : ℕ))]'(Nat.lt_of_le_of_lt inf_le_left (Nat.sub_lt (NeZero.pos n) Nat.one_pos)) - r[i]) (-k) k : ℤ) : ℕ)]'(Add_Clip_Neg.lt.AddMul2_1 k _))[t])
  (h_K'' : ∀ (i : Fin n) (m : Fin (⌈((n ⊓ (l + u - 1) : ℕ) : ℚ) / d⌉ : ℕ)) (t : Fin d_z),
    K''[i][m][t] = (w[(((k : ℤ) + clip (r[(n - 1) ⊓ ((β[i] : ℕ) + d * (m : ℕ))]'(Nat.lt_of_le_of_lt inf_le_left (Nat.sub_lt (NeZero.pos n) Nat.one_pos)) - r[i]) (-k) k : ℤ) : ℕ)]'(Add_Clip_Neg.lt.AddMul2_1 k _))[t]) :
-- imply
  cast (congrArg (fun m => Fin m → Fin d_z → ℝ)
      (compact_len (d := d) (l := l) (u := u) (n := n) h_sum h_β h_ζ i))
    (Function.getSliceFin K''[i] ⟨0, ⌈((ζ[i] : ℚ) - β[i]) / d⌉, 1⟩) =
  cast (congrArg (fun m => Fin m → Fin d_z → ℝ)
      (shift_len (d := d) (l := l) (u := u) (n := n) h_sum h_β h_ζ i))
    (Function.getSliceFin A[i] ⟨0, (ζ[i] : ℤ) - β[i], (d : ℤ)⟩) := by
-- proof
  refine compact_slice_of_entries (d := d) (compact_len h_sum h_β h_ζ i) (shift_len h_sum h_β h_ζ i) ?_
  intro p h_c h_dr
  funext t
  change K''[i][(⟨p, h_c⟩ : Fin _)][t] = A[i][(⟨d * p, h_dr⟩ : Fin _)][t]
  rw [h_K'' i ⟨p, h_c⟩ t, h_A i ⟨d * p, h_dr⟩ t]
  simp [Nat.add_comm]

/--
Dilated sliding-window attention with relative position embeddings at integer
positions \(r\). Each query attends only inside its dilated band, and the
compact relative matrices store the same window starting at column zero.
The usual \(1/\sqrt{d_z}\) score scaling is absorbed into \(Q\), matching
[the dilated Matrix lemma](?lemma=Matrix.XEqGetDotGetSoftmaxAddGetDot_AddTS_Slice0MulSubBandPart_Sub_1.Lt0Sum₁BandPart_Sub_1).
-/
@[path]
private lemma indexed
  [NeZero (n : ℕ)] [NeZero (d : ℕ)] [NeZero (l : ℕ)] [NeZero (u : ℕ)]
  {d_z k : ℕ}
  {r : Fin n → ℤ}
-- given
  (Q K V : ℝ ^ (n × d_z))
  («w^K» «w^V» : ℝ ^ (2 * k + 1 × d_z))
  (h_sum : 0 < ((𝟙[n, n] : ℝ* ^ (n × n)).band_part (l - 1) (u - 1) d).sum₁) :
-- imply
  let β (i : Fin n) : ℤ := ((i : ℤ) - l + 1) ⊔ ((i : ℤ) - l + 1) % d
  let ζ (i : Fin n) : ℕ := n ⊓ ((i : ℕ) + u)
  let K' (i : Fin n) : ℝ ^ (n × d_z) :=
    [j < n]
      «w^K»[(((k : ℤ) + clip (r[j] - r[i]) (-k) k : ℤ) : ℕ)]'(Add_Clip_Neg.lt.AddMul2_1 k _)
  let V' (i : Fin n) : ℝ ^ (n × d_z) :=
    [j < n]
      «w^V»[(((k : ℤ) + clip (r[j] - r[i]) (-k) k : ℤ) : ℕ)]'(Add_Clip_Neg.lt.AddMul2_1 k _)
  let K'' (i : Fin n) : ℝ ^ (n ⊓ (l + u - 1) × d_z) :=
    [j < (n ⊓ (l + u - 1))]
      «w^K»[(((k : ℤ) + clip (r[(n - 1) ⊓ ((j : ℕ) + (β[i] : ℕ))]'(Nat.lt_of_le_of_lt inf_le_left (Nat.sub_lt (NeZero.pos n) Nat.one_pos)) - r[i]) (-k) k : ℤ) : ℕ)]'(Add_Clip_Neg.lt.AddMul2_1 k _)
  let V'' (i : Fin n) : ℝ ^ (n ⊓ (l + u - 1) × d_z) :=
    [j < (n ⊓ (l + u - 1))]
      «w^V»[(((k : ℤ) + clip (r[(n - 1) ⊓ ((j : ℕ) + (β[i] : ℕ))]'(Nat.lt_of_le_of_lt inf_le_left (Nat.sub_lt (NeZero.pos n) Nat.one_pos)) - r[i]) (-k) k : ℤ) : ℕ)]'(Add_Clip_Neg.lt.AddMul2_1 k _)
  have := All_EqLengthS.Lt0Sum₁BandPart_Sub_1 (d := d) (l := l) (u := u) h_sum
  letI := fun i : Fin n => Fact.mk (this i)
  ((((((Q[:, _] : ℝ ^ (n × 1 × d_z)) ⬝ ((Kᵀ : ℝ ^ (n × d_z × n)) + (K'ᵀ : ℝ ^ (n × d_z × n))) : Fin n → ℝ ^ (1 × n))[:, 0] : ℝ* ^ (n × n)) + ((𝟙[n, n] : ℝ* ^ (n × n)).band_part (l - 1) (u - 1) d - (𝟙[n, n] : ℝ* ^ (n × n))) * ∞).softmax[:, _] : ℝ* ^ (n × 1 × n)) ⬝ (((V : ℝ* ^ (n × d_z)) : ℝ* ^ (n × n × d_z)) + ((V' : Fin n → ℝ* ^ (n × d_z)) : ℝ* ^ (n × n × d_z))) : Fin n → ℝ* ^ (1 × d_z))[:, 0] ≈
    (↑([i < n]
      ((Q[i] ⬝ (K[β[i]:ζ[i]:d]ᵀ + (K''[i][0:ζ[i]-β[i]:d] : Fin (Slice.length ⟨β[i], ζ[i], d⟩ n) → Fin d_z → ℝ)ᵀ)).softmax ⬝ (V[β[i]:ζ[i]:d] + (V''[i][0:ζ[i]-β[i]:d] : Fin (Slice.length ⟨β[i], ζ[i], d⟩ n) → Fin d_z → ℝ)))) : ℝ* ^ (n × d_z)) := by
-- proof
  intro β ζ K' V' K'' V'' hlen i s
  have hM :=
    main
      (d := d) (l := l) (u := u) (n := n) (d_z := d_z)
      (Q := Q) (K := K) (V := V) (K' := K') (V' := V') h_sum
  refine (hM i s).trans (XEq.of.Eq ?_)
  congr! (config := { typeEqs := true })

/--
Compact form of dilated relative attention: the relative key and value tables
store one entry per dilated window slot, and each query reads the prefix of
length \(\lceil(\zeta_i-\beta_i)/d\rceil\). Scaling is absorbed into \(Q\).
This is the compact form of
[dilated relative attention](?lemma=Matrix.XEqGetDotGetSoftmaxAddGetDot_AddTS_Slice0MulSubBandPart_Sub_1.Lt0Sum₁BandPart_Sub_1.indexed).
-/
@[path]
private lemma compact
  [NeZero (n : ℕ)] [NeZero (d : ℕ)] [NeZero (l : ℕ)] [NeZero (u : ℕ)]
  {d_z k : ℕ}
  {r : Fin n → ℤ}
-- given
  (Q K V : ℝ ^ (n × d_z))
  («w^K» «w^V» : ℝ ^ (2 * k + 1 × d_z))
  (h_sum : 0 < ((𝟙[n, n] : ℝ* ^ (n × n)).band_part (l - 1) (u - 1) d).sum₁) :
-- imply
  let β (i : Fin n) : ℤ := ((i : ℤ) - l + 1) ⊔ ((i : ℤ) - l + 1) % d
  let ζ (i : Fin n) : ℕ := n ⊓ ((i : ℕ) + u)
  let K' (i : Fin n) : ℝ ^ (n × d_z) :=
    [j < n]
      «w^K»[(((k : ℤ) + clip (r[j] - r[i]) (-k) k : ℤ) : ℕ)]'(Add_Clip_Neg.lt.AddMul2_1 k _)
  let V' (i : Fin n) : ℝ ^ (n × d_z) :=
    [j < n]
      «w^V»[(((k : ℤ) + clip (r[j] - r[i]) (-k) k : ℤ) : ℕ)]'(Add_Clip_Neg.lt.AddMul2_1 k _)
  let K'' (i : Fin n) : ℝ ^ ((⌈((n ⊓ (l + u - 1) : ℕ) : ℚ) / d⌉ : ℕ) × d_z) :=
    [j < (⌈((n ⊓ (l + u - 1) : ℕ) : ℚ) / d⌉ : ℕ)]
      «w^K»[(((k : ℤ) + clip (r[(n - 1) ⊓ ((β[i] : ℕ) + d * (j : ℕ))]'(Nat.lt_of_le_of_lt inf_le_left (Nat.sub_lt (NeZero.pos n) Nat.one_pos)) - r[i]) (-k) k : ℤ) : ℕ)]'(Add_Clip_Neg.lt.AddMul2_1 k _)
  let V'' (i : Fin n) : ℝ ^ ((⌈((n ⊓ (l + u - 1) : ℕ) : ℚ) / d⌉ : ℕ) × d_z) :=
    [j < (⌈((n ⊓ (l + u - 1) : ℕ) : ℚ) / d⌉ : ℕ)]
      «w^V»[(((k : ℤ) + clip (r[(n - 1) ⊓ ((β[i] : ℕ) + d * (j : ℕ))]'(Nat.lt_of_le_of_lt inf_le_left (Nat.sub_lt (NeZero.pos n) Nat.one_pos)) - r[i]) (-k) k : ℤ) : ℕ)]'(Add_Clip_Neg.lt.AddMul2_1 k _)
  have := compact_len (d := d) (l := l) (u := u) (n := n) (β := β) (ζ := ζ) h_sum (fun _ => rfl) (fun _ => rfl)
  letI := fun i : Fin n => Fact.mk (this i)
  ((((((Q[:, _] : ℝ ^ (n × 1 × d_z)) ⬝ ((Kᵀ : ℝ ^ (n × d_z × n)) + (K'ᵀ : ℝ ^ (n × d_z × n))) : Fin n → ℝ ^ (1 × n))[:, 0] : ℝ* ^ (n × n)) + ((𝟙[n, n] : ℝ* ^ (n × n)).band_part (l - 1) (u - 1) d - (𝟙[n, n] : ℝ* ^ (n × n))) * ∞).softmax[:, _] : ℝ* ^ (n × 1 × n)) ⬝ (((V : ℝ* ^ (n × d_z)) : ℝ* ^ (n × n × d_z)) + ((V' : Fin n → ℝ* ^ (n × d_z)) : ℝ* ^ (n × n × d_z))) : Fin n → ℝ* ^ (1 × d_z))[:, 0] ≈
    (↑([i < n]
      ((Q[i] ⬝ (K[β[i]:ζ[i]:d]ᵀ + (K''[i][:⌈((ζ[i] : ℚ) - β[i]) / d⌉] : Fin (Slice.length ⟨β[i], ζ[i], d⟩ n) → Fin d_z → ℝ)ᵀ)).softmax ⬝ (V[β[i]:ζ[i]:d] + (V''[i][:⌈((ζ[i] : ℚ) - β[i]) / d⌉] : Fin (Slice.length ⟨β[i], ζ[i], d⟩ n) → Fin d_z → ℝ)))) : ℝ* ^ (n × d_z)) := by
-- proof
  intro β ζ K' V' K'' V'' hlen i s
  let A (i : Fin n) : ℝ ^ (n ⊓ (l + u - 1) × d_z) :=
    [j < (n ⊓ (l + u - 1))]
      «w^K»[(((k : ℤ) + clip (r[(n - 1) ⊓ ((j : ℕ) + (β[i] : ℕ))]'(Nat.lt_of_le_of_lt inf_le_left (Nat.sub_lt (NeZero.pos n) Nat.one_pos)) - r[i]) (-k) k : ℤ) : ℕ)]'(Add_Clip_Neg.lt.AddMul2_1 k _)
  let B (i : Fin n) : ℝ ^ (n ⊓ (l + u - 1) × d_z) :=
    [j < (n ⊓ (l + u - 1))]
      «w^V»[(((k : ℤ) + clip (r[(n - 1) ⊓ ((j : ℕ) + (β[i] : ℕ))]'(Nat.lt_of_le_of_lt inf_le_left (Nat.sub_lt (NeZero.pos n) Nat.one_pos)) - r[i]) (-k) k : ℤ) : ℕ)]'(Add_Clip_Neg.lt.AddMul2_1 k _)
  have hlenS := All_EqLengthS.Lt0Sum₁BandPart_Sub_1 (d := d) (l := l) (u := u) (n := n) h_sum
  let := fun i : Fin n => Fact.mk (hlenS i)
  have hM :=
    indexed
      (n := n) (d := d) (l := l) (u := u) (d_z := d_z) (k := k) (r := r)
      (Q := Q) (K := K) (V := V) («w^K» := «w^K») («w^V» := «w^V») h_sum
  refine (hM i s).trans (XEq.of.Eq ?_)
  have h_β : ∀ i : Fin n, β[i] = ((i : ℤ) - l + 1) ⊔ ((i : ℤ) - l + 1) % d := fun _ => rfl
  have h_ζ : ∀ i : Fin n, ζ[i] = n ⊓ ((i : ℕ) + u) := fun _ => rfl
  let := Fact.mk (hlen i)
  let := Fact.mk (hlenS i)
  have hK :
    (K''[i][:⌈((ζ[i] : ℚ) - β[i]) / d⌉] : Fin (Slice.length ⟨β[i], ζ[i], d⟩ n) → Fin d_z → ℝ) =
      (A[i][0:ζ[i]-β[i]:d] : Fin (Slice.length ⟨β[i], ζ[i], d⟩ n) → Fin d_z → ℝ) := by
    simpa [K'', A] using indexed_compact_slice (w := «w^K») (β := β) (ζ := ζ) (A := A) (K'' := K'') (i := i) h_sum h_β h_ζ (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  have hV :
    (V''[i][:⌈((ζ[i] : ℚ) - β[i]) / d⌉] : Fin (Slice.length ⟨β[i], ζ[i], d⟩ n) → Fin d_z → ℝ) =
      (B[i][0:ζ[i]-β[i]:d] : Fin (Slice.length ⟨β[i], ζ[i], d⟩ n) → Fin d_z → ℝ) := by
    simpa [V'', B] using indexed_compact_slice (w := «w^V») (β := β) (ζ := ζ) (A := B) (K'' := V'') (i := i) h_sum h_β h_ζ (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  apply congrArg Hyperreal.ofReal
  simp only [A, B, K'', V'', Matrix.of_apply, GetElem.fin] at hK hV ⊢
  erw [← hK, ← hV]


-- created on 2021-12-26
-- updated on 2027-01-01
