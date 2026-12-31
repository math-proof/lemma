import Lemma.Matrix.XEqSumS_Mul_Get.Injective
import Instance.Coe.FunctionFin.FunctionFin
import Instance.SMul.Function.Matrix
import Instance.Transpose.Matrix.Matrix
open Matrix Hyperreal
open scoped Matrix Transpose


/--
Masking attention to a nonempty set of distinct positions agrees up to
infinitesimals with gathering the corresponding keys and values before
computing attention. The index type enforces the range constraint and
injectivity ensures distinct positions. Scaling is absorbed into `Q`.
-/
@[path]
private lemma main
  [NeZero (m : ℕ)]
  {n d_z : ℕ}
  {d : Fin m → Fin n}
-- given
  (h : d.Injective)
  (Q K V : ℝ ^ (n × d_z)) :
-- imply
  ((Q * Kᵀ : ℝ* ^ (n × n)) + (([j < n] (j ∈ Finset.univ.image d : Bool).toNat : Fin n → ℝ*) • (𝟙[n, n] : ℝ* ^ (n × n)) - (𝟙[n, n] : ℝ* ^ (n × n))) * ∞).softmax * (V : ℝ* ^ (n × d_z)) ≈
    (↑((Q * ([j < m] K[d[j]] : ℝ ^ (m × d_z))ᵀ).softmax * ([j < m] V[d[j]] : ℝ ^ (m × d_z))) : ℝ* ^ (n × d_z)) := by
-- proof
  have hΞ : ([j < n] (j ∈ Finset.univ.image d : Bool).toNat : Fin n → ℝ*) • (𝟙[n, n] : ℝ* ^ (n × n)) =
      ([_ < n] [j < n] (j ∈ Finset.univ.image d : Bool).toNat : ℝ* ^ (n × n)) := by
    ext i j
    simp [Matrix.of_apply]
    exact mul_one _
  rw [hΞ]
  intro i a
  have hbr (M : ℝ* ^ (n × n)) :
    (M + (([_ < n] [j < n] (j ∈ Finset.univ.image d : Bool).toNat : ℝ* ^ (n × n)) - (𝟙[n, n] : ℝ* ^ (n × n))) * ∞) =
      (M - ((𝟙[n, n] : ℝ* ^ (n × n)) - ([_ < n] [j < n] (j ∈ Finset.univ.image d : Bool).toNat : ℝ* ^ (n × n))) * ∞) := by
    ext i j
    change M i j + (([_ < n] [j < n] (j ∈ Finset.univ.image d : Bool).toNat : ℝ* ^ (n × n)) - (𝟙[n, n] : ℝ* ^ (n × n))) i j * ∞ =
      M i j - ((𝟙[n, n] : ℝ* ^ (n × n)) - ([_ < n] [j < n] (j ∈ Finset.univ.image d : Bool).toNat : ℝ* ^ (n × n))) i j * ∞
    simp only [Matrix.sub_apply, Matrix.of_apply, Nat.cast_one]
    ring
  erw [hbr]
  exact XEqSumS_Mul_Get.Injective h (Q * Kᵀ) i (fun j => V[j][a])


-- created on 2022-01-09
-- updated on 2027-01-01
