import Lemma.Matrix.XEqMulSoftmaxAdd_MulSub_1Infty_Stack_VecMulSoftmax_Get_Slice.Dvd
import Instance.Data.Fin.Coe
import Instance.HAdd.Matrix_Fin.Function_Matrix_Fin.Function_Matrix_Fin
open Matrix Hyperreal Vector
open scoped Matrix


/--
Dilated sliding-window attention with relative position bias, written without the usual
`1 / √d_z` score scaling: by convention `√d_z` is absorbed into `Q`. For each query row `i`,
the masked attention output is equal to the softmax over the dilated band slice
`β[i], β[i] + d, …` below `ζ[i] = min(n, i + u)`, where
`β[i] = (i - l + 1) ⊔ ((i - l + 1) mod d)`.
-/
@[path]
private lemma main
  {n d_z l u d : ℕ}
  {Q K V : ℝ ^ [n, d_z]}
  {K' V' : Fin n → ℝ ^ [n, d_z]}
-- given
  (h_d : d > 0)
  (h_dl : (d : ℤ) ∣ (l : ℤ) - 1)
  (h_l : l > 0)
  (h_u : u > 0)
  (i : Fin n) :
-- imply
  let β (i : Fin n) : ℤ := ((i : ℤ) - l + 1) ⊔ ((i : ℤ) - l + 1) % d
  let ζ (i : Fin n) : ℕ := n ⊓ ((i : ℕ) + u)
  ((((Matrix.of fun p => Q[p] ᵥ* (Kᵀ + K'[p]ᵀ) : ℝ ^ [n, n]) : ℝ* ^ [n, n]) + ((𝟙[n, n] : ℝ* ^ [n, n]).band_part (l - 1) (u - 1) d - (𝟙[n, n] : ℝ* ^ [n, n])) * ∞).softmax[i] ᵥ* (V + V'[i] : ℝ* ^ [n, d_z])) ≈
    ↑(((Q[i] ᵥ* (K[β[i]:ζ[i]:d]ᵀ + K'[i][β[i]:ζ[i]:d]ᵀ)).softmax ᵥ* (V + V'[i] : ℝ ^ [n, d_z])[β[i]:ζ[i]:d])) := by
-- proof
  intro β ζ s
  let A : ℝ ^ [n, n] := Matrix.of fun p q => ∑ t, Q p t * (K q t + K' p q t)
  have : NeZero d := ⟨Nat.pos_iff_ne_zero.mp h_d⟩
  have hl : ((l - 1 : ℕ) : ℤ) = (l : ℤ) - 1 := by
    rw [Nat.cast_sub (Nat.succ_le_of_lt h_l)]
    norm_num
  have h_dl' : (d : ℤ) ∣ ((l - 1 : ℕ) : ℤ) := by
    simpa only [hl] using h_dl
  have hmain := XEqMulSoftmaxAdd_MulSub_1Infty_Stack_VecMulSoftmax_Get_Slice.Dvd
    (n := n) (d_z := d_z) (l := l - 1) (u := u - 1) (d := d) h_dl' A
    (V + V'[i])
  refine (hmain i s).trans (XEq.of.Eq ?_)
  have harg : (i : ℤ) - ((l - 1 : ℕ) : ℤ) = (i : ℤ) - l + 1 := by
    rw [hl]
    ring
  have hβ : ((i : ℤ) - ((l - 1 : ℕ) : ℤ)) ⊔ ((i : ℤ) - ((l - 1 : ℕ) : ℤ)) % (d : ℤ) = β i := by
    simp only [β, harg]
  have hζ : n ⊓ ((i : ℕ) + (u - 1) + 1) = ζ i := by
    simp only [ζ, Nat.add_assoc, Nat.sub_add_cancel (Nat.succ_le_of_lt h_u)]
  simp only [Matrix.of_apply, GetElem.fin]
  let f (p : ℤ × ℤ) : ℝ :=
    ((Function.softmax (Function.getSliceFin (A i) ⟨p.1, p.2, (d : ℤ)⟩) ᵥ* Function.getSliceFin (V + V'[i]) ⟨p.1, p.2, (d : ℤ)⟩) s)
  have hp : (((i : ℤ) - ((l - 1 : ℕ) : ℤ)) ⊔ ((i : ℤ) - ((l - 1 : ℕ) : ℤ)) % (d : ℤ),
      ((n ⊓ ((i : ℕ) + (u - 1) + 1) : ℕ) : ℤ)) = (β i, (ζ i : ℤ)) := by
    exact Prod.ext hβ (congrArg (fun k : ℕ => (k : ℤ)) hζ)
  apply congrArg Hyperreal.ofReal
  show f (((i : ℤ) - ((l - 1 : ℕ) : ℤ)) ⊔ ((i : ℤ) - ((l - 1 : ℕ) : ℤ)) % (d : ℤ),
      ((n ⊓ ((i : ℕ) + (u - 1) + 1) : ℕ) : ℤ)) = f (β i, (ζ i : ℤ))
  exact congrArg f hp


-- created on 2026-10-11
-- updated on 2026-12-15
