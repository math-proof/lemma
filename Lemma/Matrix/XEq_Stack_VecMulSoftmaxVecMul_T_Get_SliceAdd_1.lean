import Lemma.Matrix.BandPart.of.Ge_Sub_1
import Lemma.Matrix.XEq_Stack_VecMulSoftmaxVecMul_T_Get_Slice_Add_1
open Hyperreal Matrix Vector
set_option maxHeartbeats 500000


/-- Each query attends to the key and value prefixes ending at its own position.
The query rows in `Q` already include the attention scale. -/
@[path]
private lemma main
  [NeZero (n : ℕ)]
  {d_z : ℕ}
-- given
  (Q K V : ℝ ^ (n × d_z)) :
-- imply
  (((Q * Kᵀ : ℝ* ^ (n × n)) + ((𝟙[n, n] : ℝ* ^ (n × n)).tril - (𝟙[n, n] : ℝ* ^ (n × n))) * ∞).softmax * (V : ℝ* ^ (n × d_z))) ≈
    ↑([i < n]
        (Q[i] ᵥ* K[:((i : ℕ) + 1 : ℕ)]ᵀ).softmax ᵥ* V[:((i : ℕ) + 1 : ℕ)] : ℝ ^ (n × d_z)) := by
-- proof
  have hband :
    (𝟙[n, n] : ℝ* ^ (n × n)).tril =
      (𝟙[n, n] : ℝ* ^ (n × n)).band_part (n - 1) 0 :=
    (BandPart.of.Ge_Sub_1 (Nat.le_refl (n - 1))).symm
  rw [hband]
  rw [BandPart.eq.TriuTril_Neg (𝟙[n, n] : ℝ* ^ (n × n))]
  refine (XEq_Stack_VecMulSoftmaxVecMul_T_Get_Slice_Add_1
    (l := n - 1) Q K V).trans (XEq.of.Eq ?_)
  refine congrArg (fun A : ℝ ^ (n × d_z) => (A : ℝ* ^ (n × d_z))) ?_
  refine congrArg Matrix.of ?_
  funext i
  have hnat : (i : ℕ) - (n - 1) = 0 := by omega
  rw [hnat, Int.natCast_zero]


-- created on 2023-06-18
-- updated on 2026-12-26
