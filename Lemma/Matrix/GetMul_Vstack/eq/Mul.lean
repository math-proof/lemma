import Def.Matrix_Fin.MatrixFin_Fin.Matrix_Fin
import Instance.CoeDep.FunctionFin_Function.Type.Matrix_Fin
import Lemma.Vector.GetCast.eq.Get.of.Eq
import Lemma.Vector.GetGet_Slice0.eq.Get
import Lemma.Matrix.MulDiv_TSum₁.eq.Stack_DivSumS
import Def.Matrix_Fin.Matrix_Fin.Int
import Def.Matrix.Function
import Instance.Coe.FunctionFin.FunctionFin1FunctionFin
import Instance.Transpose.FunctionFin_Function.FunctionFin_Function
import Instance.HDiv.MatrixFin.FunctionFin_FunctionFin1.MatrixFin
import Notation.Transpose
open Matrix Finset List Vector
open scoped Matrix Transpose


/--
Appending tokens preserves earlier outputs of the causal attention in equations
(7) and (10) of [Linear Attention, part 1](http://myhz0606.com/article/linear_attention_p1).

This generalizes causal softmax attention to any pairwise similarity function
\(\sigma\). Over the reals, choosing \(\sigma(q,k)=\exp(q k^\top / \sqrt{r})\) recovers scaled
dot-product softmax attention. Choosing \(\sigma(q,k)=\phi(q)\phi(k)^\top\)
gives linear attention.

Prefix invariance requires no positivity assumption on \(\sigma\). Each earlier
row uses the same scores, row sum and values before and after the extension.
-/
@[path]
private lemma main
  [Semifield α]
  {n m r p : ℕ}
  {Q K : α ^ (n × r)}
  {V : α ^ (n × p)}
  {Q' K' : α ^ (m × r)}
  {V' : α ^ (m × p)}
  {σ : (Fin r → α) → (Fin r → α) → α} :
-- imply
  let A {s : ℕ} (X Y : α ^ (s × r)) : α ^ (s × s) :=
    ([i < s] [j < s] σ X[i] Y[j]).tril
  let B {s : ℕ} (X Y : α ^ (s × r)) : α ^ (s × s) :=
    A X Y / ((A X Y).sum₁ : Fin 1 → Fin s → α)ᵀ
  have : Fact (Slice.length ⟨0, (n : ℤ), 1⟩ (n + m) = n) :=
    ⟨by simpa using LengthSlice.eq.SubMin n (n + m) 0⟩
  ((B (Matrix.vstack Q Q') (Matrix.vstack K K') * Matrix.vstack V V')[:n] : α ^ (n × p)) = B Q K * V := by
-- proof
  intro A B _
  have h : n ≤ n + m := Nat.le_add_right n m
  have hv {d : ℕ} (X : α ^ (n × d)) (Y : α ^ (m × d)) (j : Fin n) :
    (Matrix.vstack X Y)[j.castLE h] = X[j] := by
    funext a
    simp [Matrix.vstack, GetElem.getElem, j.isLt]
  ext i a
  have he : Slice.length ⟨0, (n : ℤ), 1⟩ (n + m) = n := Fact.out
  have hcast := GetCast.eq.Get.of.Eq.fun he (B (Matrix.vstack Q Q') (Matrix.vstack K K') * Matrix.vstack V V')[:n] i
  have hslice := GetGet_Slice0.eq.Get.fun (b := n) (B (Matrix.vstack Q Q') (Matrix.vstack K K') * Matrix.vstack V V') (i.cast he.symm)
  symm
  refine congrFun (Eq.trans ?_ (hslice.symm.trans hcast.symm)) a
  change (B Q K * V)[i] = (B (Matrix.vstack Q Q') (Matrix.vstack K K') * Matrix.vstack V V')[i.castLE h]
  have hs {M : Type _} [AddCommMonoid M] (f : Fin (n + m) → M) :
    (∑ j ∈ Iic i, f (j.castLE h)) = ∑ j ∈ Iic (i.castLE h), f j := by
    apply sum_bij (fun j _ => j.castLE h)
    · simp only [mem_Iic, Fin.le_def, Fin.val_castLE, imp_self, implies_true]
    · exact fun _ _ _ _ he => Fin.ext (congrArg (@Fin.val (n + m)) he)
    ·
      intro j hj
      have hj := mem_Iic.mp hj
      change j.val ≤ i.val at hj
      refine ⟨⟨j.val, by omega⟩, mem_Iic.mpr ?_, ?_⟩
      · exact hj
      · rfl
    ·
      intros
      rfl
  have hL := congrFun (MulDiv_TSum₁.eq.Stack_DivSumS σ Q K V) i
  have hR := congrFun (MulDiv_TSum₁.eq.Stack_DivSumS σ (Matrix.vstack Q Q') (Matrix.vstack K K') (Matrix.vstack V V')) (i.castLE h)
  refine hL.trans ?_
  refine Eq.trans ?_ hR.symm
  funext b
  rw [Matrix.of_apply, Matrix.of_apply]
  rw [← hs (fun j => σ (Matrix.vstack Q Q')[i.castLE h] (Matrix.vstack K K')[j]),
    ← hs (fun j => σ (Matrix.vstack Q Q')[i.castLE h] (Matrix.vstack K K')[j] • (Matrix.vstack V V')[j])]
  simp only [hv]


-- created on 2026-12-25
-- updated on 2026-12-27
