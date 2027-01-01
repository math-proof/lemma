import Lemma.Matrix.Lt0Sum.Dvd
import Lemma.Matrix.XEqMulSoftmaxSub_Mul_Infty_Stack_VecMulSoftmax_Get_Slice.Lt0Sum₁BandPartGet1
open Matrix Hyperreal Vector
open scoped Matrix
set_option maxHeartbeats 500000


/--
Dilated sliding-window attention with band lower reach `l`, upper reach `u` and step `d`,
for an arbitrary logit matrix: masking the logits by the dilated band `(l, u, d)` and applying
softmax to `V` gives, for every query row `i`, the exponential-weighted average of the value
rows `β[i], β[i] + d, β[i] + 2d, …` below `ζ[i] = min(n, i + u + 1)`, normalised by the sum
of those exponential weights, where `β[i] = max(i - l, (i - l) mod d)`.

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
  {n d_z l u : ℕ}
-- given
  (h_dl : (d : ℤ) ∣ (l : ℤ))
  (A : ℝ ^ (n × n))
  (V : ℝ ^ (n × d_z)) :
-- imply
  let β (i : Fin n) : ℤ := ((i : ℤ) - l) ⊔ ((i : ℤ) - l) % d
  let ζ (i : Fin n) : ℕ := n ⊓ ((i : ℕ) + u + 1)
  ((A : ℝ* ^ (n × n)) - ((𝟙[n, n] : ℝ* ^ (n × n)) - (𝟙[n, n] : ℝ* ^ (n × n)).band_part l u d) * ∞).softmax * (V : ℝ* ^ (n × d_z)) ≈
    ↑([i < n] (A[i][β[i]:ζ[i]:d].softmax ᵥ* V[β[i]:ζ[i]:d]) : ℝ ^ (n × d_z)) := by
-- proof
  intro β ζ
  if hn : n = 0 then
    subst hn
    apply XEq.of.Eq
    ext i j
    exact i.elim0
  else
    have : NeZero n := ⟨hn⟩
    refine (XEqMulSoftmaxSub_Mul_Infty_Stack_VecMulSoftmax_Get_Slice.Lt0Sum₁BandPartGet1
      (h_sum := Lt0Sum.Dvd (α := ℝ) h_dl) A V).trans (XEq.of.Eq ?_)
    congr


-- created on 2026-12-06
-- updated on 2027-01-01
