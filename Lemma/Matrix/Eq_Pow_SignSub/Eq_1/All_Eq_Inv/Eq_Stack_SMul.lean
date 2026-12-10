import Syntax.LinearAlgebra.Matrix.Notation
import Syntax.LinearAlgebra.Matrix.Pow
import Theorem.Matrix.EqGet.Type
import Instance.LinearAlgebra.Matrix.SignPow
open Matrix Real
open scoped Matrix


/-- If each frequency row is linear in the token index, its entries are scalar multiples of the base row. -/
private lemma theta_apply
  {n d : ℕ}
  {θ : ℝ ^ [n, d]}
  {τ : Fin d → ℝ}
-- given
  (hθ : θ = [i < n] ((i : ℝ) • τ))
  (p : Fin n)
  (t : Fin d) :
-- imply
  θ p t = τ[t] * (p : ℝ) := by
-- proof
  simp [hθ, Pi.smul_apply]
  ring

/--
For a linear angle schedule \(\theta_i = i \tau\), the rotation of the difference of two rows is the
signed power of the rotation at the absolute index difference:
\(\mathcal{R}(\theta_k - \theta_i) = \mathcal{R}(\theta_{|k - i|})^{\operatorname{sgn}(k - i)}\),
for any family \(\mathcal{R}\) that sends zero to the identity and negation to the inverse.
-/
@[path]
private lemma main
  {n d : ℕ}
  {θ : ℝ ^ [n, d]}
  {τ : Fin d → ℝ}
  {ℛ : (Fin d → ℝ) → ℝ ^ [d + d, d + d]}
-- given
  (hθ : θ = [i < n] ((i : ℝ) • τ))
  (h : ∀ φ, ℛ (-φ) = (ℛ φ)⁻¹)
  (hzero : ℛ 0 = 1)
  (i k : Fin n) :
-- imply
  ℛ ((θ[k] - θ[i])) =
    ℛ (θ[(⟨(k - i : ℤ).natAbs, by omega⟩ : Fin n)] : Fin d → ℝ) ^
      (k - i : ℤ).sign := by
-- proof
  if hlt : (k : ℕ) < (i : ℕ) then
    have hsign : (k - i : ℤ).sign = -1 := by
      apply Int.sign_eq_neg_one_of_neg
      omega
    have hle : (k : ℕ) ≤ (i : ℕ) := Nat.le_of_lt hlt
    have habs : (k - i : ℤ).natAbs = (i : ℕ) - (k : ℕ) := by
      have hsub : (k - i : ℤ) = -(i - k : ℤ) := by ring
      rw [hsub, Int.natAbs_neg]
      have hcoe (p : Fin n) : (p : ℤ) = ((p : ℕ) : ℤ) := by simp
      rw [hcoe i, hcoe k, (Int.ofNat_sub hle).symm]
      simp
    rw [hsign]
    rw [show ℛ (θ[(⟨(k - i : ℤ).natAbs, by omega⟩ : Fin n)] : Fin d → ℝ) ^ (-1 : ℤ) =
        Matrix.signPow (A := ℛ (θ[(⟨(k - i : ℤ).natAbs, by omega⟩ : Fin n)] : Fin d → ℝ)) (-1) from rfl]
    simp [Matrix.signPow]
    rw [← h]
    apply congrArg
    funext t
    simp only [Pi.sub_apply, Pi.neg_apply, theta_apply hθ]
    rw [show (k - i : ℤ).natAbs = (i : ℕ) - (k : ℕ) from habs]
    rw [Nat.cast_sub hle]
    ring
  else if heq : (k : ℕ) = (i : ℕ) then
    have hsign : (k - i : ℤ).sign = 0 := by
      have hsub : (k : ℤ) - (i : ℤ) = 0 := by omega
      simp [hsub]
    rw [hsign]
    change _ = (1 : ℝ ^ [d + d, d + d])
    rw [← hzero]
    apply congrArg
    funext t
    simp only [Pi.sub_apply, Pi.zero_apply, getElem_apply, theta_apply hθ, heq]
    ring
  else
    have hgt : (i : ℕ) < (k : ℕ) := by
      omega
    have hle : (i : ℕ) ≤ (k : ℕ) := Nat.le_of_lt hgt
    have hsign : (k - i : ℤ).sign = 1 := by
      apply Int.sign_eq_one_of_pos
      omega
    have habs : (k - i : ℤ).natAbs = (k : ℕ) - (i : ℕ) := by
      omega
    rw [hsign]
    rw [show ℛ (θ[(⟨(k - i : ℤ).natAbs, by omega⟩ : Fin n)] : Fin d → ℝ) ^ (1 : ℤ) =
        Matrix.signPow (A := ℛ (θ[(⟨(k - i : ℤ).natAbs, by omega⟩ : Fin n)] : Fin d → ℝ)) 1 from rfl]
    simp [Matrix.signPow]
    apply congrArg
    funext t
    simp only [Pi.sub_apply, theta_apply hθ]
    rw [show (k - i : ℤ).natAbs = (k : ℕ) - (i : ℕ) from habs]
    rw [Nat.cast_sub hle]
    ring


-- created on 2026-12-10
