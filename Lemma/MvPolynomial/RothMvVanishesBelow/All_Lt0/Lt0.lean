module
public import Instance.GetElem.FunctionFin.Nat.Type.Fun_Lt
public import Lemma.Vector.RothMvWeightFun_Mul.eq.DivRothMvWeight.All_Lt0.Lt0
open MathlibExt.NumberTheory.RothAuxiliary Fin


@[path]
private lemma main
  [CommRing R]
  {m k : ℕ}
  {P : MvPolynomial (Fin m) R} {x : Fin m → R} {r : Fin m → ℕ} {t : ℝ}
-- given
  (h_P : rothMvVanishesBelow P x r t)
  (h_k : k > 0)
  (h_r : ∀ h : Fin m, r[h] > 0) :
-- imply
  rothMvVanishesBelow P x (fun (h : Fin m) ↦ k * r[h]) (t / k) := by
-- proof
  intro i hi
  apply h_P i
  have hdiv : rothMvWeight (fun h : Fin m ↦ k * r[h]) i = rothMvWeight r i / k :=
    Vector.RothMvWeightFun_Mul.eq.DivRothMvWeight.All_Lt0.Lt0 i h_k h_r
  rw [hdiv] at hi
  exact (div_lt_div_iff_of_pos_right (by exact_mod_cast h_k)).mp hi


-- created on 2026-10-21
-- updated on 2026-11-29
