import Lemma.Matrix.XEqSoftmaxSub_Mul_InftyDiv_TSum₁.All_Any_Get
import Def.Matrix.Matrix
open Matrix Hyperreal
open scoped Matrix


/--
If every row contains a visible entry, zeroing the hidden scores before applying
the additive mask changes the softmax probabilities by at most an infinitesimal.
-/
@[path]
private lemma main
  {n m : ℕ}
  {Ξ : Bool ^ (n × m)}
-- given
  (A : ℝ ^ (n × m))
  (h : ∀ i : Fin n, ∃ j : Fin m, Ξ[i][j]) :
-- imply
  ((A : ℝ* ^ (n × m)) + ((Ξ : ℝ* ^ (n × m)) - (𝟙[n, m] : ℝ* ^ (n × m))) * ∞).softmax ≈
    ((A : ℝ* ^ (n × m)) ⊙ (Ξ : ℝ* ^ (n × m)) + ((Ξ : ℝ* ^ (n × m)) - (𝟙[n, m] : ℝ* ^ (n × m))) * ∞).softmax := by
-- proof
  let B : ℝ ^ (n × m) := A ⊙ Ξ
  have hB : (A : ℝ* ^ (n × m)) ⊙ (Ξ : ℝ* ^ (n × m)) = (B : ℝ* ^ (n × m)) := by
    ext i j
    simp only [B, Matrix.hadamard_apply, Matrix.of_apply]
    cases Ξ i j <;> simp
  rw [hB]
  have hbr (M : ℝ ^ (n × m)) :
    ((M : ℝ* ^ (n × m)) - ((𝟙[n, m] : ℝ* ^ (n × m)) - (Ξ : ℝ* ^ (n × m))) * ∞) =
      ((M : ℝ* ^ (n × m)) + ((Ξ : ℝ* ^ (n × m)) - (𝟙[n, m] : ℝ* ^ (n × m))) * ∞) := by
    ext i j
    change (M : ℝ* ^ (n × m)) i j - ((𝟙[n, m] : ℝ* ^ (n × m)) - (Ξ : ℝ* ^ (n × m))) i j * ∞ =
      (M : ℝ* ^ (n × m)) i j + ((Ξ : ℝ* ^ (n × m)) - (𝟙[n, m] : ℝ* ^ (n × m))) i j * ∞
    simp only [Matrix.sub_apply, Matrix.of_apply, Nat.cast_one]
    ring
  have hE : B.exp ⊙ Ξ = A.exp ⊙ Ξ := by
    ext i j
    simp only [B, Matrix.hadamard_apply, Matrix.of_apply, Matrix.exp, Exp.exp]
    cases Ξ i j <;> simp
  have h' := XEqSoftmaxSub_Mul_InftyDiv_TSum₁.All_Any_Get B h
  dsimp only at h'
  rw [hE] at h'
  rw [hbr B] at h'
  have hA := XEqSoftmaxSub_Mul_InftyDiv_TSum₁.All_Any_Get A h
  rw [hbr A] at hA
  exact hA.trans h'.symm


-- created on 2022-04-26
-- updated on 2026-12-23
