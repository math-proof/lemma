import Instance.Transpose.Matrix.Matrix
import Instance.CoeDep.FunctionFin_Function.Type.Matrix_Fin
import Def.Matrix_Fin.MatrixFin_Fin.Matrix_Fin
import Lemma.Vector.GetCast.eq.Get.of.Eq
import Lemma.Vector.GetGet_Slice0.eq.Get
import Lemma.Matrix.GetMul_Vstack.eq.Mul
open Matrix List Vector
open scoped Matrix Transpose


/--
Appending input rows preserves all previous block outputs for the ε-free
causal linear attention in equations (16), (17), and (20) of
[Linear Attention, part 1](http://myhz0606.com/article/linear_attention_p1).
The two prefixes share the Q/K/V projections and rowwise normalization, and
the residual is added from the original input row.
-/
@[path]
private lemma main
  [Semifield α]
  {n k d r : ℕ}
  {X : α ^ (n × d)}
  {X' : α ^ (k × d)}
-- given
  («W^q» «W^k» : α ^ (d × r))
  («W^v» : α ^ (d × d))
  -- φ: shared elementwise Q/K feature activation after the Q/K projections (same φ for both prefixes).
  (φ : α → α)

  -- F: shared rowwise feed-forward output map applied independently to each resulting d-vector (any row-to-row map).
  (F : (Fin d → α) → (Fin d → α)) :
-- imply
  let Q {s : ℕ} (Z : α ^ (s × d)) := (Z * «W^q»).map φ
  let K {s : ℕ} (Z : α ^ (s × d)) := (Z * «W^k»).map φ
  let A {s : ℕ} (Z : α ^ (s × d)) : α ^ (s × s) :=
    (Q Z * (K Z)ᵀ).tril
  let O {s : ℕ} (Z : α ^ (s × d)) :=
    F ∘ (A Z / ((A Z).sum₁ : Fin 1 → Fin s → α)ᵀ * (Z * «W^v») + Z)
  have : Fact (Slice.length ⟨0, (n : ℤ), 1⟩ (n + k) = n) :=
    ⟨by simpa using LengthSlice.eq.SubMin n (n + k) 0⟩
  ((O (Matrix.vstack X X'))[:n] : α ^ (n × d)) = O X := by
-- proof
  intro Q K A O _
  have he : Slice.length ⟨0, (n : ℤ), 1⟩ (n + k) = n := Fact.out
  have hget (M : α ^ (n + k × d)) (i : Fin n) :
    (M[:n] : α ^ (n × d))[i] = M[i.castLE (Nat.le_add_right n k)] := by
    refine (GetCast.eq.Get.of.Eq.fun he M[:n] i).trans ?_
    exact GetGet_Slice0.eq.Get.fun (b := n) M (i.cast he.symm)
  have hrow (i : Fin n) : (O X)[i] = (O (Matrix.vstack X X'))[i.castLE (Nat.le_add_right n k)] := by
    have hx : X[i] = (Matrix.vstack X X')[i.castLE (Nat.le_add_right n k)] := by
      funext a
      simp [Matrix.vstack, GetElem.getElem, i.isLt]
    have hm {p : ℕ} (W : α ^ (d × p)) :
      Matrix.vstack (X * W) (X' * W) = Matrix.vstack X X' * W := by
      ext t j
      by_cases ht : t.val < n <;> simp [Matrix.vstack, Matrix.mul_apply, ht]
    have hp (W : α ^ (d × r)) :
      Matrix.vstack ((X * W).map φ) ((X' * W).map φ) = (Matrix.vstack X X' * W).map φ := by
      rw [← hm]
      ext t j
      by_cases ht : t.val < n <;> simp [Matrix.vstack, ht]
    have ht := GetMul_Vstack.eq.Mul
      (Q := (X * «W^q»).map φ) (K := (X * «W^k»).map φ) (V := X * «W^v»)
      (Q' := (X' * «W^q»).map φ) (K' := (X' * «W^k»).map φ) (V' := X' * «W^v»)
      (σ := fun q k => q ⬝ᵥ k)
    dsimp only at ht
    rw [hp, hp, hm] at ht
    refine congrArg F (congrArg₂ (· + ·) ?_ hx)
    exact (congrArg (fun M : α ^ (n × d) => M[i]) ht).symm.trans (hget _ i)
  ext i j
  exact congrFun ((hget (O (Matrix.vstack X X')) i).trans (hrow i).symm) j


-- created on 2026-12-25
-- updated on 2026-12-27
