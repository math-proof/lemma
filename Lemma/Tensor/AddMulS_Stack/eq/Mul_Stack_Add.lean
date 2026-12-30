import Lemma.Tensor.GetAdd.eq.AddGetS
import Def.FunctionFin_Tensor.Tensor_Cons
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.AddMulS_Stack.eq.Mul_Stack_Add)
- [comm](?lemma=Tensor.Mul_Stack_Add.eq.AddMulS_Stack)
-/
@[path, comm]
private lemma main
  [Mul α] [Add α] [LeftDistribClass α]
-- given
  (X : Tensor α (n :: s))
  (a b : Fin n → Tensor α s) :
-- imply
  X * [i < n] a[i] + X * [i < n] b[i] = X * [i < n] (a[i] + b[i]) := by
-- proof
  rw [← left_distrib]
  apply congrArg (fun S : Tensor α (n :: s) => X * S)
  apply Eq.of.All_EqGetS.fin
  intro i
  exact (GetAdd.eq.AddGetS ([i < n] a[i]) ([i < n] b[i]) i).trans
    ((congrArg₂ HAdd.hAdd (EqGetStack.fin a i) (EqGetStack.fin b i)).trans
      (EqGetStack.fin (fun i => a[i] + b[i]) i).symm)

@[path, comm]
private lemma ndarray
  [Mul α] [Add α] [LeftDistribClass α]
-- given
  (X : NDArray α (n :: s))
  (a b : Fin n → NDArray α s) :
-- imply
  X * [i : n] a[i] + X * [i : n] b[i] = X * [i : n] (a[i] + b[i]) := by
-- proof
  apply congrArg NDArray.mk
  funext j
  simp only [HAdd.hAdd, Add.add, HMul.hMul, Mul.mul, NDArray.Stack]
  exact (left_distrib _ _ _).symm

@[path, comm]
private lemma «fun»
  [Mul α] [Add α] [LeftDistribClass α]
-- given
  (X : Tensor α (n :: s))
  (a b : ℕ → Tensor α s) :
-- imply
  X * [i < n] a i + X * [i < n] b i = X * [i < n] (a i + b i) :=
-- proof
  main X (fun i => a i) (fun i => b i)

@[path, comm]
private lemma ndarray_fun
  [Mul α] [Add α] [LeftDistribClass α]
-- given
  (X : NDArray α (n :: s))
  (a b : ℕ → NDArray α s) :
-- imply
  X * [i : n] a i + X * [i : n] b i = X * [i : n] (a i + b i) :=
-- proof
  ndarray X (fun i => a i) (fun i => b i)


-- created on 2026-09-02
-- updated on 2026-12-21
