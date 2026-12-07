import Lemma.Matrix.XEqMulSoftmaxAdd_MulSub_1Infty_Stack_DivVecMulGetS_SliceGet.All_LtGetS.All_Eq_Min_Add.All_Eq_Max_ModAddSub.Dilated
open Matrix Hyperreal Vector
open scoped Matrix


/--
Undilated sliding-window attention with band lower reach `l` and upper reach `u`, for an
arbitrary logit matrix: masking the logits by the band `(l, u)` and applying softmax to `V`
gives, for every query row `i`, the exponential-weighted average of the value rows
`β[i], β[i] + 1, …` below `ζ[i] = min(n, i + u + 1)`, normalised by the sum of those
exponential weights, where `β[i] = i - l` (and `0` for `i < l`).

This is the step-`d = 1` case of the dilated sliding-window lemma: the band keeps every
offset `j - i` in `[-l, u]` and the slice step is the default `1`.

In the HuggingFace `transformers` sense (`config.sliding_window`), `window_size` is the
number of key positions a query attends to, including itself. The band keeps exactly the
integer offsets `j - i` in the inclusive interval `[-l, u]`, so `window_size` is determined
by `window_size = u - (-l) + 1 = l + u + 1` (`l` positions to the left, `u` to the right,
plus the query itself). For the usual causal sliding window (`u = 0`) this reads
`window_size = l + 1`, i.e. `l = window_size - 1`.
-/
@[path]
private lemma main
  {n d_z : ℕ}
  {l u : ℕ}
-- given
  (A : ℝ ^ [n, n])
  (V : ℝ ^ [n, d_z]) :
-- imply
  let β (i : Fin n) : ℕ := (i : ℕ) - l
  let ζ (i : Fin n) : ℕ := n ⊓ ((i : ℕ) + u + 1)
  let Ξ := (𝟙[n, n] : ℝ* ^ [n, n]).band_part l u 1
  ((A : ℝ* ^ [n, n]) + (Ξ - 1) * ∞).softmax * (V : ℝ* ^ [n, d_z]) ≈
    ↑([i < n] (A.exp[i][β[i]:ζ[i]] ᵥ* V[β[i]:ζ[i]] /
        A.exp[i][β[i]:ζ[i]].sum) : ℝ ^ [n, d_z]) := by
-- proof
  intro β ζ Ξ
  have hβ (i : Fin n) :
    β[i] = (((i : ℤ) - l) ⊔ ((i : ℤ) - l) % 1).toNat := by
    simp only [β, getElem_fin_fin_apply]
    have hmod : ((i : ℤ) - l) % 1 = 0 := by omega
    rw [hmod, ← Int.toNat_sub]
    if h : 0 ≤ (i : ℤ) - l then
      rw [max_eq_left h]
    else
      have hle : (i : ℤ) - l ≤ 0 := by omega
      rw [max_eq_right hle, Int.toNat_eq_zero.mpr hle]
      rfl
  convert XEqMulSoftmaxAdd_MulSub_1Infty_Stack_DivVecMulGetS_SliceGet.All_LtGetS.All_Eq_Min_Add.All_Eq_Max_ModAddSub.Dilated
    (d := 1) (h_dl := one_dvd _) A V using 1
  congr
  funext i j
  unfold Matrix.of
  erw [Equiv.refl_apply, Equiv.refl_apply]
  rw [hβ i]
  simp [ζ]


-- created on 2026-12-06
