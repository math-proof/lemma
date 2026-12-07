import Lemma.Matrix.XEqMulSoftmaxAdd_MulSub_1Infty_Stack_DivVecMulGetS_SliceGetS
open Matrix Hyperreal Vector
open scoped Matrix


/--
Causal (GPT-style) sliding-window attention with window reach `l`, for an arbitrary logit
matrix: masking the logits by the causal band `(l, 0)` and applying softmax to `V` gives,
for every query row `i`, the exponential-weighted average of the value rows
`β[i], β[i] + 1, …, i` (the last `l + 1` rows up to and including `i`), normalised by the
sum of those exponential weights, where `β[i] = i - l` (and `0` for `i < l`).

This is the case `u = 0` of the undilated sliding-window lemma: every query
attends only to itself and the `l` preceding positions. In the HuggingFace `transformers`
sense (`config.sliding_window`) this is `window_size = l + 1`; the standard (unbounded)
causal GPT attention is recovered for `l ≥ n - 1`, since then `β[i] = 0` for every row.
-/
@[path]
private lemma main
  {n d_z l : ℕ}
-- given
  (A : ℝ ^ [n, n])
  (V : ℝ ^ [n, d_z]) :
-- imply
  ((A : ℝ* ^ [n, n]) + ((𝟙[n, n] : ℝ* ^ [n, n]).band_part l 0 - 1) * ∞).softmax *
    (V : ℝ* ^ [n, d_z]) ≈
    ↑([i < n] (A.exp[i][((i : ℕ) - l : ℕ):((i : ℕ) + 1 : ℕ)] ᵥ*
        V[((i : ℕ) - l : ℕ):((i : ℕ) + 1 : ℕ)] /
        A.exp[i][((i : ℕ) - l : ℕ):((i : ℕ) + 1 : ℕ)].sum) : ℝ ^ [n, d_z]) := by
-- proof
  convert XEqMulSoftmaxAdd_MulSub_1Infty_Stack_DivVecMulGetS_SliceGetS (u := 0) A V using 1
  congr
  funext i j
  unfold Matrix.of
  erw [Equiv.refl_apply, Equiv.refl_apply]
  simp only [getElem_fin_fin_apply, Nat.add_zero]
  refine congrArg (fun z : ℤ =>
    (Hyperreal.ofReal ((Function.getSliceFin A.exp[i] ⟨(((i : ℕ) - l : ℕ) : ℤ), z, 1⟩ ᵥ*
        Function.getSliceFin V ⟨(((i : ℕ) - l : ℕ) : ℤ), z, 1⟩ /
      Function.sum (Function.getSliceFin A.exp[i] ⟨(((i : ℕ) - l : ℕ) : ℤ), z, 1⟩)) j))) ?_
  simp


-- created on 2026-12-06
-- updated on 2026-12-07
