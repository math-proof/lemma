import Lemma.Tensor.Mul_Neg.eq.NegMul
import Lemma.Tensor.NegStack.eq.Stack_Neg
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.NegMul_Stack.eq.Mul_Stack_Neg)
- [comm](?lemma=Tensor.Mul_Stack_Neg.eq.NegMul_Stack)
-/
@[path, comm]
private lemma main
  [Mul α] [HasDistribNeg α]
-- given
  (X : Tensor α (n :: s))
  (a : (Fin n) → Tensor α s) :
-- imply
  -(X * [i < n] a i) = X * [i < n] (-a i) := by
-- proof
  rw [NegMul.eq.Mul_Neg, NegStack.eq.Stack_Neg]

@[path, comm]
private lemma ndarray
  [Mul α] [HasDistribNeg α]
-- given
  (X : NDArray α (n :: s))
  (a : Fin n → NDArray α s) :
-- imply
  -(X * [i : n] a[i]) = X * [i : n] (-a[i]) := by
-- proof
  rw [NegMul.eq.Mul_Neg.ndarray, NegStack.eq.Stack_Neg.ndarray]

@[path, comm]
private lemma «fun»
  [Mul α] [HasDistribNeg α]
-- given
  (X : Tensor α (n :: s))
  (a : ℕ → Tensor α s) :
-- imply
  (-(X * [i < n] a i)) = X * [i < n] (-a i) :=
-- proof
  main X (fun i => a i)

@[path, comm]
private lemma ndarray_fun
  [Mul α] [HasDistribNeg α]
-- given
  (X : NDArray α (n :: s))
  (a : ℕ → NDArray α s) :
-- imply
  -(X * [i : n] a i) = X * [i : n] (-a i) :=
-- proof
  ndarray X (fun i => a i)


-- created on 2026-09-02
-- updated on 2026-12-20
