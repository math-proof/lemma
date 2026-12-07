import Lemma.Matrix.XEqMulSoftmaxAdd_MulSub_1Infty_Stack_DivVecMulGetS_SliceGet.All_LtGetS.All_Eq_Min_Add.All_Eq_Max_ModAddSub.Dilated
open Matrix Hyperreal Vector
open scoped Matrix
set_option maxHeartbeats 500000


/--
Dilated sliding-window attention with band lower reach `l`, upper reach `u` and step `d`:
masking the logits `QKᵀ/√d` by the dilated band `(l, u, d)` and applying softmax to
`V` gives, for every query row `i`, the exponential-weighted average of the value rows
`β[i], β[i] + d, β[i] + 2d, …` below `ζ[i] = min(n, i + u + 1)`, normalised by the sum of those
exponential weights, where `β[i] = max(i - l, (i - l) mod d)`.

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
  [NeZero (d : ℕ)]
  {n d_z : ℕ}
  {l u : ℕ}
-- given
  (h_dl : (d : ℤ) ∣ (l : ℤ))
  (Q K V : ℝ ^ [n, d_z]) :
-- imply
  let β (i : Fin n) : ℕ := (((i : ℤ) - l) ⊔ ((i : ℤ) - l) % d).toNat
  let ζ (i : Fin n) : ℕ := n ⊓ ((i : ℕ) + u + 1)
  let A : ℝ ^ [n, n] := Q * Kᵀ / √(d_z : ℝ)
  let Ξ := (𝟙[n, n] : ℝ* ^ [n, n]).band_part l u d
  (((A : ℝ* ^ [n, n]) + (Ξ - 1) * ∞).softmax * (V : ℝ* ^ [n, d_z])) ≈
    ↑([i < n] (A.exp[i][β[i]:ζ[i]:d] ᵥ* V[β[i]:ζ[i]:d] /
        A.exp[i][β[i]:ζ[i]:d].sum) : ℝ ^ [n, d_z]) := by
-- proof
  intro β ζ A Ξ
  exact XEqMulSoftmaxAdd_MulSub_1Infty_Stack_DivVecMulGetS_SliceGet.All_LtGetS.All_Eq_Min_Add.All_Eq_Max_ModAddSub.Dilated
    (l := l) (u := u) (d := d) (n := n) (d_z := d_z) h_dl A V


-- created on 2026-12-06
