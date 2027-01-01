import Lemma.Matrix.XEqSoftmaxSub_Mul_InftyDiv_TStack_SumExpGet.Lt0Sum₁BandPartGet1
import Lemma.Matrix.Lt0Sum.Dvd
open Matrix Hyperreal
open scoped Matrix Transpose


/--
The undilated band-masked softmax matrix equals, infinitesimally, the entrywise masked softmax:
an entry `(i, j)` survives exactly when `j - i` lies in the inclusive band `[-l, u]`, in which
case it is `A[i][j].exp` divided by the sum of exponentials over the row slice from
`β[i] = max(i - l, 0)` to `ζ[i] = min(n, i + u + 1)`, and is zero otherwise.
-/
@[path]
private lemma main
  {n l u : ℕ}
-- given
  (A : ℝ ^ (n × n)) :
-- imply
  ((A : ℝ* ^ (n × n)) - ((𝟙[n, n] : ℝ* ^ (n × n)) - (𝟙[n, n] : ℝ* ^ (n × n)).band_part l u) * ∞).softmax ≈
    A.exp.band_part l u / (([i < n] A[i][((i : ℕ) - l : ℕ):(n ⊓ ((i : ℕ) + u + 1) : ℕ)].exp.sum : Fin n → ℝ) :
      Fin 1 → Fin n → ℝ)ᵀ := by
-- proof
  have h_pos : 0 < ((𝟙[n, n] : ℝ ^ (n × n)).band_part l u).sum₁ := by
    intro i
    have : NeZero n := ⟨(Fin.pos i).ne'⟩
    exact Lt0Sum.Dvd (α := ℝ) (n := n) (l := l) (u := u) (d := 1) (by simp) i
  refine (XEqSoftmaxSub_Mul_InftyDiv_TStack_SumExpGet.Lt0Sum₁BandPartGet1
    (d := 1) (h_pos := h_pos) A).trans (XEq.of.Eq ?_)
  congr
  funext i j
  simp only [HDiv.hDiv, Transpose.transpose, Function.transpose]
  have hβ : ((i : ℤ) - l) ⊔ ((i : ℤ) - l) % 1 = (((i : ℕ) - l : ℕ) : ℤ) := by
    have hmod : ((i : ℤ) - l) % 1 = 0 := by omega
    rw [hmod]
    if h : l ≤ (i : ℕ) then
      rw [Int.ofNat_sub h, max_eq_left (by omega)]
    else
      have hle : (i : ℕ) ≤ l := by omega
      rw [Nat.sub_eq_zero_of_le hle, Nat.cast_zero, max_eq_right (by omega)]
  refine congrArg (fun z : ℤ =>
    Hyperreal.ofReal
      (Div.div (A.exp.band_part l u 1 i j)
        (Function.sum (Function.exp (Function.getSliceFin A[i]
          ⟨z, ↑(n ⊓ ((i : ℕ) + u + 1)), 1⟩))))) hβ


-- created on 2026-12-17
-- updated on 2027-01-01
