import Instance.Data.Fin.Dot
import Lemma.Matrix.Dot.eq.Fun_MulGetS
import Instance.GetElem.MatrixFin.Nat.Function.Fun_Lt
import Lemma.Matrix.Mul.eq.Sum_Mul_Submatrix_Mk_Id
import Lemma.Matrix.VecMulSoftmaxVecMul_T_Vstack.eq.DivAddS
open Matrix
open scoped Matrix
set_option maxHeartbeats 800000


/--
Multi-head attention (MHA) at one causal decoding step. The rows of X are the n previous
token representations of width d, and x is the new token representation.
These can be input embeddings or hidden states from a previous layer.
Each head caches its own projected keys and values.
Only the last row is read, so the full prefix is visible. The query projection
absorbs the scale. The formula also covers an initially empty cache.
-/
@[path]
private lemma main
  [ExpField α]
  {n h d r p : ℕ}
-- given
  (X : α ^ (n × d))
  (x : Fin d → α)
  («W^q» «W^k» : α ^ (h × d × r))
  («W^v» : α ^ (h × d × p))
  («W^o» : α ^ (h × p × d)) :
-- imply
  let Y := X.vstack (x : Fin 1 → Fin d → α)
  let H (i : Fin h) := (Y * («W^q» : Fin h → α ^ (d × r))[i] * (Y * («W^k» : Fin h → α ^ (d × r))[i])ᵀ).softmax * (Y * («W^v» : Fin h → α ^ (d × p))[i])
  let K : Fin h → α ^ (n × r) := [i < h] X * («W^k» : Fin h → α ^ (d × r))[i]
  let V : Fin h → α ^ (n × p) := [i < h] X * («W^v» : Fin h → α ^ (d × p))[i]
  let q := [i < h] x ᵥ* («W^q» : Fin h → α ^ (d × r))[i]
  let k := [i < h] x ᵥ* («W^k» : Fin h → α ^ (d × r))[i]
  let v := [i < h] x ᵥ* («W^v» : Fin h → α ^ (d × p))[i]
  let w := [i < h] (q[i] ᵥ* K[i]ᵀ).exp
  let a := [i < h] Exp.exp (q[i] ⬝ᵥ k[i])
  (([i < n + 1] [j < h * p] (H[j / p]'(j.divNat.isLt))[i][j % p]'(j.modNat.isLt) : α ^ (n + 1 × h * p)) * ([j < h * p] ((«W^o» : Fin h → α ^ (p × d))[j / p]'(j.divNat.isLt))[j % p]'(j.modNat.isLt) : α ^ (h * p × d)))[n] = ∑ i : Fin h,
    ((w[i] ᵥ* V[i] + a[i] • v[i]) / (w[i].sum + a[i])) ᵥ* («W^o» : Fin h → α ^ (p × d))[i] := by
-- proof
  intro Y H K V q k v w a
  have proj {m : ℕ} (W : α ^ (d × m)) :
    Y * W = (X * W).vstack ((x ᵥ* W : Fin m → α) : Fin 1 → Fin m → α) := by
    ext i j
    by_cases hi : i.val < n <;> simp [Y, Matrix.vstack, Matrix.mul_apply, hi, vecMul, dotProduct]
  have last (W : α ^ (d × r)) : (Y * W) (Fin.last n) = x ᵥ* W := by
    rw [proj]
    funext j
    simp [Matrix.vstack]
  have headRow (i : Fin h) :
    H i (Fin.last n) = (w[i] ᵥ* V[i] + a[i] • v[i]) / (w[i].sum + a[i]) := by
    unfold H
    rw [mul_apply_eq_vecMul]
    change ((Y * («W^q» : Fin h → α ^ (d × r))[i]) (Fin.last n) ᵥ* (Y * («W^k» : Fin h → α ^ (d × r))[i])ᵀ).softmax ᵥ* (Y * («W^v» : Fin h → α ^ (d × p))[i]) = _
    rw [last, proj, proj]
    exact VecMulSoftmaxVecMul_T_Vstack.eq.DivAddS q[i] k[i] v[i] K[i] V[i]
  have hH : ((H : α ^ (h × n + 1 × p)) : Fin h → α ^ (n + 1 × p)) = H := by
    funext i
    ext t j
    exact Dot.eq.Fun_MulGetS.batch_entry H i t j
  have hM := Mul.eq.Sum_Mul_Submatrix_Mk_Id Y «W^q» «W^k» «W^v» «W^o»
  replace hM := hM.trans (Sum_0.eq.Sum_MulGetS (H : α ^ (h × n + 1 × p)) «W^o»)
  erw [hH] at hM
  refine (congrFun hM (Fin.last n)).trans ?_
  funext j
  rw [Matrix.sum_apply, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [← headRow, mul_apply_eq_vecMul]
  rfl


-- created on 2026-12-27
-- updated on 2026-12-30
