import Def.Algebra.BigOperators.Products


/--
attribute generated:
- [path](?lemma=Tensor.MatProd.eq.DotMatProd)
- [comm](?lemma=Tensor.DotMatProd.eq.MatProd)
-/
@[path, comm]
private lemma main
  [Mul α] [AddMonoidWithOne α] [CharZero α]
  {m n : ℕ}
  {f : Fin (n + 1) → Tensor α [m, m]} :
-- imply
  Tensor.matProd (n + 1) f = (Tensor.matProd n fun i => f[i.castSucc]) ⬝ᵥ f[Fin.last n] :=
-- proof
  rfl

@[path, comm]
private lemma ndarray
  [Mul α] [AddMonoidWithOne α] [CharZero α]
  {m n : ℕ}
  {f : Fin (n + 1) → NDArray α [m, m]} :
-- imply
  NDArray.matProd (n + 1) f = (NDArray.matProd n fun i => f[i.castSucc]) ⬝ᵥ f[Fin.last n] :=
-- proof
  rfl


-- created on 2020-08-29
-- updated on 2026-12-10
