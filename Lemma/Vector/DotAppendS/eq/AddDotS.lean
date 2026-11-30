import Lemma.Vector.Dot.eq.SumMul
import Lemma.Vector.MulAppendS.eq.AppendMulS
import Lemma.Vector.SumAppend.eq.AddSumS
open Vector


/--
attribute generated:
- [path](?lemma=Vector.DotAppendS.eq.AddDotS)
- [comm](?lemma=Vector.DotAppendS.eq.AddDotS)
-/
@[path, comm]
private lemma main
  [Mul α] [AddCommMonoid α]
-- given
  (A C : List.Vector α n)
  (B D : List.Vector α m) :
-- imply
  (A ++ B) ⬝ᵥ (C ++ D) = A ⬝ᵥ C + B ⬝ᵥ D := by
-- proof
  rw [Dot.eq.SumMul]
  rw [Dot.eq.SumMul A C]
  rw [Dot.eq.SumMul B D]
  rw [MulAppendS.eq.AppendMulS]
  rw [SumAppend.eq.AddSumS]

/-- The function view of `AddDotS`: the dot product of appended functions splits into the two blocks. -/
@[path, comm, Fun]
private lemma Fun
  [Mul α] [AddCommMonoid α]
-- given
  (A C : Fin n → α)
  (B D : Fin m → α) :
-- imply
  (A ++ B) ⬝ᵥ (C ++ D) = A ⬝ᵥ C + B ⬝ᵥ D := by
-- proof
  rw [show ((A ++ B) ⬝ᵥ (C ++ D)) = ∑ i, Fin.append A B i * Fin.append C D i from rfl]
  rw [show (A ⬝ᵥ C) = ∑ i, A[i] * C[i] from rfl]
  rw [show (B ⬝ᵥ D) = ∑ i, B[i] * D[i] from rfl]
  rw [Fin.sum_univ_add]
  simp [Fin.append_left, Fin.append_right]


-- created on 2026-08-24
-- updated on 2026-11-30
