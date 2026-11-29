module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public section


/--
[pderiv_comm_poly](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/TwoDimDFS.lean)
-/
@[path]
private lemma main
  {i j : Fin 2}
  {f : MvPolynomial (Fin 2) ℝ} :
-- imply
  MvPolynomial.pderiv i (f.pderiv j) = MvPolynomial.pderiv j (f.pderiv i) := by
-- proof
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p k hp =>
    simp [MvPolynomial.pderiv_X, Derivation.leibniz]
    rw [hp]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [Pi.single, Function.update] <;> ring


-- created on 2026-10-23
-- updated on 2026-11-29
