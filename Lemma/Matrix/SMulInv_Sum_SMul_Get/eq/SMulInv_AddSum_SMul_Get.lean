import Instance.Coe.FunctionFin.FunctionFin1FunctionFin
import Def.Matrix_Fin.MatrixFin_Fin.Matrix_Fin
import Instance.HDiv.Function.Type.Function
import Mathlib.Algebra.BigOperators.Fin
import Syntax.Term.Pow_Prod
import Theorem.Matrix.EqGet.Type
open Matrix
open scoped Matrix


/--
Appending one key and value to a cache gives the same normalized attention as
using the whole extended sequence. The past weights are recomputed for the
current query. The similarity can be an exponential score or a feature dot product.
-/
@[path]
private lemma main
  [AddCommMonoid α]
  [Mul α]
  [Div α]
  {n r p : ℕ}
-- given
  (σ : (Fin r → α) → (Fin r → α) → α)
  (q k : Fin r → α)
  (v : Fin p → α)
  (K : α ^ (n × r))
  (V : α ^ (n × p)) :
-- imply
  (∑ j : Fin (n + 1), σ q (K.vstack (k : Fin 1 → Fin r → α))[j] • (V.vstack (v : Fin 1 → Fin p → α))[j]) / (∑ j : Fin (n + 1), σ q (K.vstack (k : Fin 1 → Fin r → α))[j]) =
    ((∑ j : Fin n, σ q K[j] • V[j]) + σ q k • v) / ((∑ j : Fin n, σ q K[j]) + σ q k) := by
-- proof
  simp only [Fin.sum_univ_castSucc]
  have h {d : ℕ} (X : α ^ (n × d)) (x : Fin d → α) :
    ∀ i : Fin n, (X.vstack (x : Fin 1 → Fin d → α)) i.castSucc = X i := by
    intro i
    funext j
    simp [Matrix.vstack, i.isLt]
  have hl {d : ℕ} (X : α ^ (n × d)) (x : Fin d → α) :
    (X.vstack (x : Fin 1 → Fin d → α)) (Fin.last n) = x := by
    funext j
    simp [Matrix.vstack]
  simp only [getElem_apply, h, hl]


-- created on 2026-12-25
-- updated on 2026-12-27
