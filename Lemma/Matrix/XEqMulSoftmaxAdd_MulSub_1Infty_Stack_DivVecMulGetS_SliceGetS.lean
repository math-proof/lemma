import Lemma.Matrix.XEqMulSoftmaxAdd_MulSub_1Infty_Stack_VecMulSoftmax_Get_Slice.Dvd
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
  {n d_z l u : ℕ}
-- given
  (A : ℝ ^ (n × n))
  (V : ℝ ^ (n × d_z)) :
-- imply
  let β (i : Fin n) : ℕ := (i : ℕ) - l
  let ζ (i : Fin n) : ℕ := n ⊓ ((i : ℕ) + u + 1)
  ((A : ℝ* ^ (n × n)) + ((𝟙[n, n] : ℝ* ^ (n × n)).band_part l u - (𝟙[n, n] : ℝ* ^ (n × n))) * ∞).softmax *
    (V : ℝ* ^ (n × d_z)) ≈
    ↑([i < n] (A[i][β[i]:ζ[i]].softmax ᵥ* V[β[i]:ζ[i]]) : ℝ ^ (n × d_z)) := by
-- proof
  intro β ζ
  have hβ (i : Fin n) :
    (β[i] : ℤ) = ((i : ℤ) - l) ⊔ ((i : ℤ) - l) % 1 := by
    simp only [β, GetElem.fin]
    have hmod : ((i : ℤ) - l) % 1 = 0 := by omega
    rw [hmod]
    if h : l ≤ (i : ℕ) then
      rw [Int.ofNat_sub h, max_eq_left (by omega)]
    else
      have hle : (i : ℕ) ≤ l := by omega
      rw [Nat.sub_eq_zero_of_le hle, Nat.cast_zero, max_eq_right (by omega)]
  rw [← neg_sub (𝟙[n, n] : ℝ* ^ (n × n)) _]
  have hneg (M : ℝ* ^ (n × n)) : -M * ∞ = -(M * ∞) := by
    ext i j
    exact neg_mul (M i j) ∞
  rw [hneg, ← _root_.sub_eq_add_neg]
  convert XEqMulSoftmaxAdd_MulSub_1Infty_Stack_VecMulSoftmax_Get_Slice.Dvd
    (d := 1) (h_dl := one_dvd _) A V using 1
  congr
  funext i j
  unfold Matrix.of
  erw [Equiv.refl_apply, Equiv.refl_apply]
  simp only [GetElem.fin]
  simp only [GetElem.fin] at hβ
  simp [ζ]
  refine congrArg (fun z : ℤ =>
    ((Function.getSliceFin (A i) ⟨z, ↑(min n ((i : ℕ) + u + 1)), 1⟩).softmax ᵥ*
        Function.getSliceFin V ⟨z, ↑(min n ((i : ℕ) + u + 1)), 1⟩) j) ?_
  exact hβ i


-- created on 2020-12-28
-- updated on 2027-01-01
