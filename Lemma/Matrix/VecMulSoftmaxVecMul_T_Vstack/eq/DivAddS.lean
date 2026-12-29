import Lemma.Matrix.SMulInv_Sum_SMul_Get.eq.SMulInv_AddSum_SMul_Get
import Def.Function.Function
import Instance.Analysis.SpecialFunctions.Exponential
open Matrix
open scoped Matrix


/--
The last softmax attention row after a key and value are appended uses the
old cache and one new score. The attention scale is absorbed into the current
query. The cache can initially be empty.
-/
@[path]
private lemma main
  [ExpField α]
  {n r p : ℕ}
-- given
  (q k : Fin r → α)
  (v : Fin p → α)
  (K : α ^ (n × r))
  (V : α ^ (n × p)) :
-- imply
  (q ᵥ* (K.vstack (k : Fin 1 → Fin r → α))ᵀ).softmax ᵥ* V.vstack (v : Fin 1 → Fin p → α) =
    ((q ᵥ* Kᵀ).exp ᵥ* V + Exp.exp (q ⬝ᵥ k) • v) / ((q ᵥ* Kᵀ).exp.sum + Exp.exp (q ⬝ᵥ k)) := by
-- proof
  rw [vecMul_eq_sum (q ᵥ* Kᵀ).exp V, Function.sum, finsum_eq_sum_of_fintype]
  refine Eq.trans ?_ (SMulInv_Sum_SMul_Get.eq.SMulInv_AddSum_SMul_Get (fun a b => Exp.exp (a ⬝ᵥ b)) q k v K V)
  have hs (X : α ^ (n + 1 × r)) (j : Fin (n + 1)) : (q ᵥ* Xᵀ).softmax j =
    Exp.exp (q ⬝ᵥ X[j]) / ∑ t : Fin (n + 1), Exp.exp (q ⬝ᵥ X[t]) := by
    unfold Function.softmax Function.sum
    rw [finsum_eq_sum_of_fintype]
    rfl
  rw [vecMul_eq_sum]
  simp only [hs, div_eq_inv_mul, mul_smul, ← Finset.smul_sum]
  exact funext fun _ => (div_eq_inv_mul _ _).symm


-- created on 2026-12-25
-- updated on 2026-12-27
