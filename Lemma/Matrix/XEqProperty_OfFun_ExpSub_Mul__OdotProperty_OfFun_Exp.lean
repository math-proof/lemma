import Lemma.Hyperreal.XEq.of.Eq
import Lemma.Matrix.XEqExpAdd_MulSub_Get1_InftyOdotExp
open Exp Hyperreal Matrix
open scoped Matrix


/--
Matrix form of the masked exponential identity, in the `1 - Ξ` orientation: for a `Bool` mask `p`
and a real matrix `A`,

\[
\exp\bigl(A - (1 - \Xi)\infty\bigr) \approx \exp(A) \odot \Xi,
\qquad
\Xi_{ij} = \mathrm{toNat}\,(p_{ij}),
\]

where `\exp` is applied entrywise, `\odot` is the Hadamard (entrywise) product, and `\approx`
is the entrywise closeness on matrices.
-/
@[path]
private lemma main
  {n : ℕ}
-- given
  (p : Bool ^ [n, n])
  (A : ℝ ^ [n, n]) :
-- imply
  let mask : ℝ* ^ [n, n] := (p.map Bool.toNat).map fun k => (k : ℝ*)
  (Matrix.of fun i j =>
      Exp.exp (((A : ℝ* ^ [n, n]) - ((𝟙[n, n] : ℝ* ^ [n, n]) - mask) * ∞) i j)) ≈
    (Matrix.of fun i j => Exp.exp (A i j : ℝ*)) ⊙ mask := by
-- proof
  intro mask i j
  have hmask : mask i j = ((p i j).toNat : ℝ*) := by
    simp only [mask, Matrix.map_apply]
  have h := XEqExpAdd_MulSub_Get1_InftyOdotExp p A i j
  simp only [Matrix.exp, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.mul_scalar_apply, Matrix.hadamard_apply] at h ⊢
  rw [hmask]
  refine (XEq.of.Eq ?_).trans h
  congr 1
  ring


-- created on 2020-12-27
-- updated on 2026-12-13
