import Lemma.Tensor.Dot.eq.SumMul__0
import Lemma.Tensor.Sum.of.Eq
import Lemma.Matrix.MulOfPowNegChooseOfMulPow.eq.MulOfOfChooseSum
open Matrix Tensor


@[path]
private lemma Comm
  [CommMagma α] [Add α] [Zero α]
-- given
  (X Y : Tensor α [n]) :
-- imply
  X ⬝ᵥ Y = Y ⬝ᵥ X := by
-- proof
  rw [Dot.eq.SumMul__0]
  rw [Dot.eq.SumMul__0]
  apply Sum.of.Eq
  apply mul_comm

@[path]
private lemma ndarray_Comm
  [CommMagma α] [Add α] [Zero α]
-- given
  (X Y : NDArray α [n]) :
-- imply
  X ⬝ᵥ Y = Y ⬝ᵥ X := by
-- proof
  apply congrArg NDArray.mk
  funext i
  simp
  congr 1
  funext a
  exact _root_.mul_comm _ _

@[path]
private lemma col_transform
  {n m d : ℕ} {x δ l : ℝ} :
-- imply
  (Matrix.of fun (i : Fin n) (j : Fin m) => x ^ (j : ℕ) * ((j : ℝ) + δ) ^ (i : ℕ)) *
    (Matrix.of fun (i : Fin m) (j : Fin (m - d)) =>
      (-l) ^ ((d : ℤ) + (j : ℕ) - (i : ℕ)) * (if (j : ℕ) ≤ i then (d.choose ((i : ℕ) - j) : ℝ) else 0)) =
    (Matrix.of fun (i j : Fin n) => ((i : ℕ).choose j : ℝ) *
      ∑ h ∈ Finset.Iio (d + 1), (d.choose h : ℝ) * (-l) ^ (d - h) * x ^ h * (h : ℝ) ^ ((i : ℤ) - (j : ℕ))) *
    (Matrix.of fun (i : Fin n) (j : Fin (m - d)) => ((j : ℝ) + δ) ^ (i : ℕ) * x ^ (j : ℕ)) := by
-- proof
  exact MulOfMulPowOfPowNegChoose.eq.MulOfChooseSumOf

@[path]
private lemma row_transform
  {n m d : ℕ} {x δ l : ℝ} :
-- imply
  (Matrix.of fun (i : Fin (m - d)) (j : Fin m) =>
      (-l) ^ ((d : ℤ) + (i : ℕ) - (j : ℕ)) * (if (i : ℕ) ≤ j then (d.choose ((j : ℕ) - i) : ℝ) else 0)) *
    (Matrix.of fun (i : Fin m) (j : Fin n) => x ^ (i : ℕ) * ((i : ℝ) + δ) ^ (j : ℕ)) =
    (Matrix.of fun (i : Fin (m - d)) (j : Fin n) => ((i : ℝ) + δ) ^ (j : ℕ) * x ^ (i : ℕ)) *
    (Matrix.of fun (i j : Fin n) => ((j : ℕ).choose i : ℝ) *
      ∑ h ∈ Finset.Iio (d + 1), (d.choose h : ℝ) * (-l) ^ (d - h) * x ^ h * (h : ℝ) ^ ((j : ℤ) - (i : ℕ))) := by
-- proof
  exact MulOfPowNegChooseOfMulPow.eq.MulOfOfChooseSum


-- created on 2020-08-16
-- updated on 2026-12-24
