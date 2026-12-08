import Lemma.Matrix.XEqMulSoftmaxAdd_MulSub_1Infty_Stack_VecMulSoftmax_Get_Slice.All_LtGetS.All_Eq_Min_AddAdd.All_Eq_Max_ModSub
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
  (A : ℝ ^ [n, n])
  (V : ℝ ^ [n, d_z]) :
-- imply
  let β (i : Fin n) : ℤ := ((i : ℤ) - l) ⊔ ((i : ℤ) - l) % d
  let ζ (i : Fin n) : ℕ := n ⊓ ((i : ℕ) + u + 1)
  ((A : ℝ* ^ [n, n]) + ((𝟙[n, n] : ℝ* ^ [n, n]).band_part l u d - 1) * ∞).softmax *
    (V : ℝ* ^ [n, d_z]) ≈
    ↑([i < n] (A[i][β[i]:ζ[i]:d].softmax ᵥ* V[β[i]:ζ[i]:d]) : ℝ ^ [n, d_z]) := by
-- proof
  intro β ζ
  let βN (i : Fin n) : ℕ := (β i).toNat
  have hβ : ∀ i : Fin n, (βN[i] : ℤ) = ((i : ℤ) - l) ⊔ ((i : ℤ) - l) % d := by
    intro i
    have hnn : 0 ≤ ((i : ℤ) - l) ⊔ ((i : ℤ) - l) % d :=
      (Int.emod_nonneg _ (by exact_mod_cast NeZero.ne d)).trans (le_max_right _ _)
    simp only [βN, β, GetElem.fin]
    rw [Int.toNat_of_nonneg hnn]
  refine (XEqMulSoftmaxAdd_MulSub_1Infty_Stack_VecMulSoftmax_Get_Slice.All_LtGetS.All_Eq_Min_AddAdd.All_Eq_Max_ModSub
    (l := l) (u := u) (d := d) (n := n) (d_z := d_z) (β := βN) (ζ := ζ)
    (h_β := hβ) (h_ζ := fun _ => rfl) ?_ A V).trans (XEq.of.Eq ?_)
  ·
    intro i
    set a : ℤ := (i.val : ℤ) - l with ha
    have hxi : (d : ℤ) ∣ a - i := by
      rw [show a - i = -(l : ℤ) by rw [ha]; ring]
      exact dvd_neg.mpr h_dl
    have hβ_le : βN[i] ≤ (i : ℕ) := by
      have hza : (βN[i] : ℤ) = a ⊔ a % d := by
        rw [hβ i]
      have hmod : a % d = (i : ℤ) % d :=
        Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hxi)
      have hβi : (βN[i] : ℤ) ≤ (i : ℤ) := by
        rw [hza]
        apply max_le
        ·
          rw [ha]
          omega
        ·
          rw [hmod]
          obtain hlt | hge := lt_or_ge (i : ℤ) d
          ·
            rw [Int.emod_eq_of_lt (by positivity) hlt]
          ·
            have hd0 : (0 : ℤ) < (d : ℤ) := by exact_mod_cast (NeZero.pos d)
            have := Int.emod_lt_of_pos (i : ℤ) hd0
            omega
      exact_mod_cast hβi
    show βN[i] < n ⊓ ((i : ℕ) + u + 1)
    refine Nat.lt_min.mpr ⟨lt_of_le_of_lt hβ_le i.isLt, ?_⟩
    omega
  ·
    congr
    funext i j
    unfold Matrix.of
    erw [Equiv.refl_apply, Equiv.refl_apply]
    simp only [GetElem.fin]
    simp only [GetElem.fin] at hβ
    refine congrArg (fun z : ℤ =>
      Hyperreal.ofReal
        (((Function.getSliceFin (A i) ⟨z, ↑(ζ i), ↑d⟩).softmax ᵥ*
            Function.getSliceFin V ⟨z, ↑(ζ i), ↑d⟩) j)) ?_
    rw [hβ i]


-- created on 2026-12-06
-- updated on 2026-12-08
