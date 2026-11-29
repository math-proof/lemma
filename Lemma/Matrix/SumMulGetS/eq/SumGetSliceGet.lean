import Lemma.Matrix.DotMulGetS.eq.DotGetSliceS
import Syntax.LinearAlgebra.Matrix.Pow
open Matrix


/--
Summing a row of the all-ones band against the values is the same as summing the corresponding
row slice:

\[
\sum_j A_{ij}\,(\mathbf{1}_{n\times n})_{\mathrm{band\_part}(l-1,u-1)}(i,j)
=\sum_{t<i+u-(i+1-l)} A_{i,\,i+1-l+t}.
\]
-/
@[path]
private lemma main
  [Semiring α]
  {n l u : ℕ} [NeZero (l : ℕ)] [NeZero (u : ℕ)]
-- given
  (A : α ^ [n, n])
  (i : Fin n) :
-- imply
  let Ξ := (Matrix.of fun (_ : Fin n) (_ : Fin n) => (1 : α)).band_part (l - 1) (u - 1)
  ∑ j : Fin n, A i j * Ξ i j =
    ∑ t : Fin (min (↑i + u) n - (↑i + 1 - l)), A i ⟨↑i + 1 - l + ↑t, by omega⟩ := by
-- proof
  intro Ξ
  have h := DotMulGetS.eq.DotGetSliceS (n := n) (l := l) (u := u) (k := 1)
    (V := Matrix.of fun (_ : Fin n) (_ : Fin 1) => (1 : α)) A i
  have h0 := congrFun h ⟨0, by decide⟩
  simpa [Ξ, Matrix.vecMul, dotProduct] using h0


-- created on 2026-11-29
