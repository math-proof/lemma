import Lemma.Matrix.BandPart.of.Ge_Sub_1
import Lemma.Matrix.XEq_Stack_VecMulSoftmaxVecMul_T_Get_Slice_Add_1
open Hyperreal Matrix Vector
open scoped Matrix


/-- For each batch, a causal band covering all earlier positions gives
attention over the key and value prefixes ending at the query. The query
rows in `Q` already include the attention scale. -/
@[path]
private lemma main
  {m n d_z l : ℕ}
-- given
  (Q K V : Fin m → ℝ ^ (n × d_z))
  (h : n - 1 ≤ l) :
-- imply
  ∀ b : Fin m,
    (((Q[b] * K[b]ᵀ : ℝ* ^ (n × n)) - ((𝟙[n, n] : ℝ* ^ (n × n)) - (𝟙[n, n] : ℝ* ^ (n × n)).tril) * ∞).softmax * (V[b] : ℝ* ^ (n × d_z))) ≈
      ↑([i < n] (Q[b][i] ᵥ* K[b][:((i : ℕ) + 1 : ℕ)]ᵀ).softmax ᵥ* V[b][:((i : ℕ) + 1 : ℕ)] : ℝ ^ (n × d_z)) := by
-- proof
  intro b
  have hband :
    (𝟙[n, n] : ℝ* ^ (n × n)).tril =
      (𝟙[n, n] : ℝ* ^ (n × n)).tril.triu (-l) :=
    (BandPart.of.Ge_Sub_1 h).symm.trans
      (BandPart.eq.TriuTril_Neg (𝟙[n, n] : ℝ* ^ (n × n)))
  rw [hband]
  refine (XEq_Stack_VecMulSoftmaxVecMul_T_Get_Slice_Add_1 (l := l) Q[b] K[b] V[b]).trans (XEq.of.Eq ?_)
  refine congrArg (fun A : ℝ ^ (n × d_z) => (A : ℝ* ^ (n × d_z))) ?_
  refine congrArg Matrix.of ?_
  funext i
  rw [Nat.sub_eq_zero_of_le ((Nat.le_sub_one_of_lt i.isLt).trans h), Int.natCast_zero]


-- created on 2024-02-29
-- updated on 2027-01-02
