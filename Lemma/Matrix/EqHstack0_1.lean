import Initialize.Tactic.Attr.Basic
import Def.LinearAlgebra.Matrix.HStack
import Def.LinearAlgebra.Matrix.VStack
import Mathlib.Data.Matrix.Basic
open Matrix


/--
The block identity matrix, written as a `2 × 2` stack of horizontal concatenations:

\[
\begin{pmatrix}
I_n & 0 \\
0   & I_m
\end{pmatrix}
= I_{n+m}.
\]
-/
@[path]
private lemma main
  [Zero α] [One α]
-- given
  (n m : ℕ) :
-- imply
  Matrix.vstack (Matrix.hstack (1 : Matrix (Fin n) (Fin n) α) (0 : Matrix (Fin n) (Fin m) α))
    (Matrix.hstack (0 : Matrix (Fin m) (Fin n) α) (1 : Matrix (Fin m) (Fin m) α)) =
  (1 : Matrix (Fin (n + m)) (Fin (n + m)) α) := by
-- proof
  ext i j
  simp only [Matrix.vstack, Matrix.hstack, Matrix.of_apply]
  if hi : (i : ℕ) < n then
    if hj : (j : ℕ) < n then
      simp [hi, hj, Matrix.one_apply, Fin.ext_iff]
    else
      have hne : i ≠ j := by
        intro h
        have hv : (i : ℕ) = (j : ℕ) := congrArg Fin.val h
        omega
      simp [hi, hj, hne]
  else
    if hj : (j : ℕ) < n then
      have hne : i ≠ j := by
        intro h
        have hv : (i : ℕ) = (j : ℕ) := congrArg Fin.val h
        omega
      simp [hi, hj, hne]
    else
      if h : i = j then
        simp [hj, h, Matrix.one_apply]
      else
        have hsub : (i : ℕ) - n ≠ (j : ℕ) - n := by
          intro hv
          apply h
          apply Fin.ext
          omega
        simp [hi, hj, h, hsub, Fin.ext_iff]


-- created on 2026-11-29
