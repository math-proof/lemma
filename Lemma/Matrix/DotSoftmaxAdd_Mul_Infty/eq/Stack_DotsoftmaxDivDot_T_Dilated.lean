import Lemma.Matrix.DotSoftmaxAdd_Mul_Infty.eq.Stack_DotSoftmax_Dilated
open Matrix Hyperreal Vector
open scoped Matrix
set_option maxHeartbeats 500000


/--
Dilated sliding-window attention with band lower reach `l`, upper reach `u` and step `d`:
masking the logits `QKᵀ/√d` by the dilated band `(l - 1, u - 1, d)` and applying softmax to
`V` gives, for every query row `i`, the exponential-weighted average of the value rows
`β[i], β[i] + d, β[i] + 2d, …` below `ζ[i] = min(n, i + u)`, normalised by the sum of those
exponential weights, where `β[i] = max(i - l + 1, (i - l + 1) mod d)`.
-/
@[path]
private lemma main
  [NeZero (l : ℕ)]
  [NeZero (u : ℕ)]
  {n d_z d : ℕ}
  {β : Fin n → ℕ}
-- given
  (h_d : d > 0)
  (h_dl : (d : ℤ) ∣ (l : ℤ) - 1)
  (h_β : ∀ i : Fin n, (β[i] : ℤ) = ((i : ℤ) - l + 1) ⊔ ((i : ℤ) - l + 1) % d)
  (Q K V : ℝ ^ [n, d_z]) :
-- imply
  let ζ (i : Fin n) : ℕ := n ⊓ ((i : ℕ) + u)
  let A : ℝ ^ [n, n] := Q * Kᵀ / √(d_z : ℝ)
  let Ξ := (𝟙[n, n] : ℝ* ^ [n, n]).band_part (l - 1) (u - 1) d
  (((A : ℝ* ^ [n, n]) + (Ξ - 1) * ∞).softmax * (V : ℝ* ^ [n, d_z])) ≈
    ↑([i < n] (A.exp[i][β[i]:ζ[i]:d] ᵥ* V[β[i]:ζ[i]:d] /
        A.exp[i][β[i]:ζ[i]:d].sum) : ℝ ^ [n, d_z]) := by
-- proof
  intro ζ A Ξ
  have : NeZero d := ⟨ne_of_gt h_d⟩
  refine DotSoftmaxAdd_Mul_Infty.eq.Stack_DotSoftmax_Dilated
    (l := l) (u := u) (d := d) (n := n) (d_z := d_z) (β := β) (ζ := ζ)
    (h_β := h_β) (h_ζ := fun _ => rfl) ?_ A V
  intro i
  have hl : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hu : 1 ≤ u := Nat.one_le_iff_ne_zero.mpr (NeZero.ne u)
  set a : ℤ := (i.val : ℤ) - l + 1 with ha
  have hxi : (d : ℤ) ∣ a - i := by
    rw [show a - i = -((l : ℤ) - 1) by rw [ha]; ring]
    exact dvd_neg.mpr h_dl
  have hβ_le : β[i] ≤ (i : ℕ) := by
    have hza : (β[i] : ℤ) = a ⊔ a % d := by
      rw [h_β i]
    have hmod : a % d = (i : ℤ) % d :=
      Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hxi)
    have hβi : (β[i] : ℤ) ≤ (i : ℤ) := by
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
          have hd0 : (0 : ℤ) < (d : ℤ) := by exact_mod_cast h_d
          have := Int.emod_lt_of_pos (i : ℤ) hd0
          omega
    exact_mod_cast hβi
  show β[i] < n ⊓ ((i : ℕ) + u)
  refine Nat.lt_min.mpr ⟨lt_of_le_of_lt hβ_le i.isLt, ?_⟩
  have : (i : ℕ) < (i : ℕ) + u := Nat.lt_add_of_pos_right hu
  omega


-- created on 2026-12-06
